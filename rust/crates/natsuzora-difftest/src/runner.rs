//! In-process execution of a test case with the Rust implementation.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use natsuzora::{NatsuzoraError, ParseErrorKind, Partials, Template};

use crate::case::{Outcome, TestCase};

/// Renders a case with the Rust implementation, normalizing the result.
pub fn run_rust(case: &TestCase) -> Outcome {
    let template = case.template_bytes();
    let partials = case.partial_bytes();
    let result = Template::parse_bytes(&template).and_then(|template| {
        if partials.is_empty() {
            return template.render(&case.data);
        }
        let dir = tempfile::tempdir().expect("failed to create tempdir for partials");
        materialize_partials(dir.path(), &partials);
        template
            .with_partials(&Partials::new(dir.path())?)
            .render(&case.data)
    });

    match result {
        Ok(output) => Outcome::Output(output),
        Err(e) => Outcome::Error(canonical_error(&e)),
    }
}

/// Same materialization rule as the shared spec tests and the Ruby
/// worker: "/a/b" -> <root>/a/_b.ntzr
fn materialize_partials(root: &Path, partials: &BTreeMap<String, Vec<u8>>) {
    for (name, content) in partials {
        let segments: Vec<&str> = name.split('/').filter(|s| !s.is_empty()).collect();
        let (last, dirs) = segments.split_last().expect("empty partial name");
        let mut path = root.to_path_buf();
        for dir in dirs {
            path.push(dir);
        }
        fs::create_dir_all(&path).expect("failed to create partial directory");
        path.push(format!("_{last}.ntzr"));
        fs::write(&path, content).expect("failed to write partial");
    }
}

/// Maps a Rust-side error to the canonical error type of the difftest
/// protocol. Mirrors `error_type_matches` in the shared spec tests:
/// the Rust implementation reports reserved-word usage as a ParseError
/// of kind `ReservedWord`.
pub fn canonical_error(error: &NatsuzoraError) -> String {
    match error {
        NatsuzoraError::ParseError(e) if e.kind == ParseErrorKind::ReservedWord => {
            "ReservedWordError".to_string()
        }
        NatsuzoraError::ParseError(_) => "ParseError".to_string(),
        NatsuzoraError::UndefinedVariable { .. } => "UndefinedVariable".to_string(),
        NatsuzoraError::TypeError { .. } => "TypeError".to_string(),
        NatsuzoraError::IncludeError { .. } => "IncludeError".to_string(),
        NatsuzoraError::ShadowingError { .. } => "ShadowingError".to_string(),
        NatsuzoraError::IoError(e) => format!("Unmapped(IoError: {e})"),
        NatsuzoraError::WithIncludeTrace { source, .. } => canonical_error(source),
    }
}

/// Renders a case with the verified core (`natsuzora-core`), normalizing the
/// result.
///
/// The core takes text, and the data as its own `Value`. The two checks that
/// are not part of it happen here, in the order of spec 6: invalid UTF-8 in
/// the template is a syntax error before anything else; a template that does
/// not parse is reported before the data is checked (spec 3.2); a partial
/// that is not valid UTF-8 reads as `{[`, which fails to parse when it is
/// included (spec 2.0, 4.6.2.1).
pub fn run_core(case: &TestCase) -> Outcome {
    use natsuzora_core::api::render_source;
    use natsuzora_core::parse::{chars_of, parse_chars};
    use natsuzora_core::types::Error;

    let canonical = |e: Error| {
        Outcome::Error(
            match e {
                Error::Parse => "ParseError",
                Error::UndefinedVariable => "UndefinedVariable",
                Error::Type => "TypeError",
                Error::Shadowing => "ShadowingError",
                Error::Include => "IncludeError",
            }
            .to_string(),
        )
    };

    let Ok(template) = String::from_utf8(case.template_bytes()) else {
        return Outcome::Error("ParseError".to_string());
    };
    if let Err(e) = parse_chars(&chars_of(&template)) {
        return canonical(e);
    }
    let Some(natsuzora_core::types::Value::Obj(root)) = json_to_value(&case.data) else {
        return Outcome::Error("TypeError".to_string());
    };
    let partials: Vec<(String, String)> = case
        .partial_bytes()
        .into_iter()
        .map(|(name, bytes)| {
            (name, String::from_utf8(bytes).unwrap_or_else(|_| "{[".to_string()))
        })
        .collect();
    match render_source(&template, &root, &partials) {
        Ok(output) => Outcome::Output(output),
        Err(e) => canonical(e),
    }
}

/// The input data as the core's `Value`, or `None` if it holds a forbidden
/// number (spec 3.2): one that is not an integer in -(2^53-1)..=2^53-1.
/// `3.0` is the integer 3.
fn json_to_value(json: &serde_json::Value) -> Option<natsuzora_core::types::Value> {
    use natsuzora_core::types::Value;
    const MAX: i64 = 9_007_199_254_740_991;
    Some(match json {
        serde_json::Value::Null => Value::Null,
        serde_json::Value::Bool(b) => Value::Bool(*b),
        serde_json::Value::Number(n) => {
            let i = match n.as_i64() {
                Some(i) => i,
                None => {
                    let f = n.as_f64()?;
                    if f.fract() != 0.0 || !(-(MAX as f64)..=MAX as f64).contains(&f) {
                        return None;
                    }
                    f as i64
                }
            };
            if !(-MAX..=MAX).contains(&i) {
                return None;
            }
            Value::Int(i)
        }
        serde_json::Value::String(s) => Value::Str(s.clone()),
        serde_json::Value::Array(xs) => {
            Value::Arr(xs.iter().map(json_to_value).collect::<Option<Vec<_>>>()?)
        }
        serde_json::Value::Object(m) => Value::Obj(
            m.iter()
                .map(|(k, v)| Some((k.clone(), json_to_value(v)?)))
                .collect::<Option<Vec<_>>>()?,
        ),
    })
}
