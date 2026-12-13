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
    match render_bytes(&case.template_bytes(), &from_serde(&case.data), &partials) {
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
