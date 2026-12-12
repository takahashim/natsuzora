//! The shared test cases (`tests/*.json` at the repository root), run
//! against the verified renderer.
//!
//! Skipped, because the verified core does not cover them yet: cases that
//! give the template or the partials as hex bytes, and cases whose data
//! holds a number that is not an integer (the data check is not part of
//! the core).

use natsuzora_core::api::render_source;
use natsuzora_core::types::{Error, Value};
use serde_json::Value as Json;

fn to_value(j: &Json) -> Option<Value> {
    Some(match j {
        Json::Null => Value::Null,
        Json::Bool(b) => Value::Bool(*b),
        Json::Number(n) => {
            let i = n.as_i64()?;
            if !(-9_007_199_254_740_991..=9_007_199_254_740_991).contains(&i) {
                return None;
            }
            Value::Int(i)
        }
        Json::String(s) => Value::Str(s.clone()),
        Json::Array(xs) => Value::Arr(xs.iter().map(to_value).collect::<Option<Vec<_>>>()?),
        Json::Object(m) => Value::Obj(
            m.iter()
                .map(|(k, v)| Some((k.clone(), to_value(v)?)))
                .collect::<Option<Vec<_>>>()?,
        ),
    })
}

fn error_of(name: &str) -> Error {
    match name {
        "ParseError" | "SyntaxError" | "ReservedWordError" => Error::Parse,
        "UndefinedVariable" => Error::UndefinedVariable,
        "TypeError" | "EmptyStringError" | "NullValueError" => Error::Type,
        "ShadowingError" => Error::Shadowing,
        "IncludeError" => Error::Include,
        other => panic!("unknown error type {other}"),
    }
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
            let Some(Value::Obj(root)) = to_value(&case["data"]) else {
                skipped += 1;
                continue;
            };
            run += 1;
            let got = render_source(template, &root, &partials);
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
