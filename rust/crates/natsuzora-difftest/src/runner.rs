//! In-process execution of a test case with the Rust implementation.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use natsuzora::{NatsuzoraError, ParseErrorKind, Partials, Policy, Template};

use crate::case::{Outcome, TestCase};

fn strs(forbid: &serde_json::Value, key: &str) -> Vec<String> {
    forbid
        .get(key)
        .and_then(|v| v.as_array())
        .map(|a| a.iter().map(|v| v.as_str().expect("forbid name").to_string()).collect())
        .unwrap_or_default()
}

/// The policy of a case (`forbid` and `allow`, `tests/README.md`): the attributes forbidden
/// in addition, and the `data-` attributes not read as script attributes.
pub fn rust_policy(forbid: Option<&serde_json::Value>, allow: Option<&serde_json::Value>) -> Policy {
    let mut p = Policy::default();
    if let Some(forbid) = forbid {
        for a in strs(forbid, "attrs") {
            p = p.forbid_attr(&a);
        }
        for a in strs(forbid, "prefixes") {
            p = p.forbid_prefix(&a);
        }
    }
    if let Some(allow) = allow {
        for a in strs(allow, "data") {
            p = p.allow_data_attr(&a);
        }
    }
    p
}

/// The same policy for the core.
pub fn core_policy(
    forbid: Option<&serde_json::Value>,
    allow: Option<&serde_json::Value>,
) -> natsuzora_core::html::Policy {
    rust_policy(forbid, allow).to_core()
}

/// Renders a case with the Rust implementation, normalizing the result.
pub fn run_rust(case: &TestCase) -> Outcome {
    let template = case.template_bytes();
    let partials = case.partial_bytes();
    let policy = rust_policy(case.forbid.as_ref(), case.allow.as_ref());
    let result = Template::parse_bytes_with_policy(&template, &policy).and_then(|template| {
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
        NatsuzoraError::ContextError { .. } => "ContextError".to_string(),
        NatsuzoraError::UnsecureNotAllowed { .. } => "UnsecureNotAllowed".to_string(),
        NatsuzoraError::IoError(e) => format!("Unmapped(IoError: {e})"),
        NatsuzoraError::WithIncludeTrace { source, .. } => canonical_error(source),
        // `NatsuzoraError` is non-exhaustive: a variant added later is not mapped.
        other => format!("Unmapped({other})"),
    }
}

/// Renders a case with the verified core (`natsuzora-core`), normalizing the
/// result. The core does everything from the bytes and the data on: the UTF-8
/// decoding (the standard library's), the parse, the data check and the
/// evaluation, in the language's order. Only the reading of the JSON data
/// into the core's `Value` is outside it (`natsuzora_core::json`).
pub fn run_core(case: &TestCase) -> Outcome {
    use natsuzora_core::api::render_bytes;
    use natsuzora_core::json::from_serde;
    use natsuzora_core::types::Error;

    let partials: Vec<(String, Vec<u8>)> = case.partial_bytes().into_iter().collect();
    let policy = core_policy(case.forbid.as_ref(), case.allow.as_ref());
    match render_bytes(&case.template_bytes(), &from_serde(&case.data), &partials, &policy) {
        Ok(output) => Outcome::Output(output),
        Err(e) => Outcome::Error(
            match e {
                Error::Parse => "ParseError",
                Error::UndefinedVariable => "UndefinedVariable",
                Error::Type => "TypeError",
                Error::Shadowing => "ShadowingError",
                Error::Include => "IncludeError",
                Error::Context => "ContextError",
            }
            .to_string(),
        ),
    }
}
