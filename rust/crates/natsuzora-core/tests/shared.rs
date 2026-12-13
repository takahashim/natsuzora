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
fn edit<T: PartialEq + Clone>(list: &mut Vec<T>, add: Vec<T>, remove: Vec<T>) {
    list.retain(|x| !remove.contains(x));
    for a in add {
        if !list.contains(&a) {
            list.push(a);
        }
    }
}

/// The policy of a case (`tests/README.md`): the default, edited.
fn policy_of(case: &Json) -> Policy {
    let mut p = Policy::default();
    let Some(Json::Object(edits)) = case.get("policy") else {
        return p;
    };
    for (item, e) in edits {
        let names = |key: &str| -> Vec<&Json> {
            e.get(key).and_then(|v| v.as_array()).map(|a| a.iter().collect()).unwrap_or_default()
        };
        if item == "forbidden_element_attrs" {
            let pair = |v: &Json| (lower(v[0].as_str().unwrap()), lower(v[1].as_str().unwrap()));
            let add = names("add").into_iter().map(pair).collect();
            let remove = names("remove").into_iter().map(pair).collect();
            edit(&mut p.forbidden_elem_attrs, add, remove);
            continue;
        }
        let add = names("add").into_iter().map(|v| lower(v.as_str().unwrap())).collect();
        let remove = names("remove").into_iter().map(|v| lower(v.as_str().unwrap())).collect();
        let list = match item.as_str() {
            "forbidden_attrs" => &mut p.forbidden_attrs,
            "forbidden_prefixes" => &mut p.forbidden_prefixes,
            "css_attrs" => &mut p.css_attrs,
            "url_attrs" => &mut p.url_attrs,
            "url_parts" => &mut p.url_parts,
            "schemes" => &mut p.schemes,
            other => panic!("unknown policy item {other}"),
        };
        edit(list, add, remove);
    }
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
