//! The shared test cases (`tests/*.json` at the repository root), run
//! against the verified renderer.
//!
//! Skipped: cases that give the template or the partials as hex bytes (the
//! difftest harness runs those, through `render_bytes`).

use natsuzora_core::api::render_source;
use natsuzora_core::html::Policy;
use natsuzora_core::json::from_serde;
use natsuzora_core::types::Error;
use serde_json::Value as Json;

fn error_of(name: &str) -> Error {
    match name {
        "ParseError" | "SyntaxError" | "ReservedWordError" => Error::Parse,
        "UndefinedVariable" => Error::UndefinedVariable,
        "TypeError" | "EmptyStringError" | "NullValueError" => Error::Type,
        "ShadowingError" => Error::Shadowing,
        "IncludeError" => Error::Include,
        "ContextError" => Error::Context,
        other => panic!("unknown error type {other}"),
    }
}

fn lower(s: &str) -> Vec<char> {
    s.chars().map(|c| c.to_ascii_lowercase()).collect()
}

/// `editNames`: remove, then add the names that are not there yet.
/// The policy of a case (`forbid` and `allow`, `tests/README.md`).
fn policy_of(case: &Json) -> Policy {
    let mut p = Policy::default();
    let names = |from: Option<&Json>, key: &str| -> Vec<Vec<char>> {
        from.and_then(|f| f.get(key))
            .and_then(|v| v.as_array())
            .map(|a| a.iter().map(|v| lower(v.as_str().unwrap())).collect())
            .unwrap_or_default()
    };
    p.extra_attrs = names(case.get("forbid"), "attrs");
    p.extra_prefixes = names(case.get("forbid"), "prefixes");
    p.allow_data = names(case.get("allow"), "data");
    p
}

#[test]
fn shared_cases() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../tests");
    let (mut run, mut skipped) = (0, 0);
    let mut failures = Vec::new();
    let mut files: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "json"))
        .collect();
    files.sort();
    for file in files {
        let doc: Json = serde_json::from_str(&std::fs::read_to_string(&file).unwrap()).unwrap();
        for case in doc["tests"].as_array().unwrap() {
            let name = format!("{}: {}", file.file_name().unwrap().to_string_lossy(), case["name"]);
            let Some(template) = case.get("template").and_then(|t| t.as_str()) else {
                skipped += 1;
                continue;
            };
            if case.get("partials_hex").is_some() {
                skipped += 1;
                continue;
            }
            let partials: Vec<(String, String)> = match case.get("partials") {
                Some(Json::Object(m)) => m
                    .iter()
                    .map(|(k, v)| (k.clone(), v.as_str().unwrap().to_string()))
                    .collect(),
                _ => Vec::new(),
            };
            let data = from_serde(&case["data"]);
            run += 1;
            let got = render_source(template, &data, &partials, &policy_of(case));
            let ok = match (case.get("expected"), case.get("error")) {
                (Some(e), _) => got.as_deref() == Ok(e.as_str().unwrap()),
                (None, Some(e)) => got == Err(error_of(e.as_str().unwrap())),
                _ => panic!("case without expectation: {name}"),
            };
            if !ok {
                failures.push(format!("{name}: got {got:?}"));
            }
        }
    }
    eprintln!("ran {run}, skipped {skipped}, failed {}", failures.len());
    assert!(failures.is_empty(), "{} failures:\n{}", failures.len(), failures.join("\n"));
}
