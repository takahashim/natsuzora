//! Integration tests using shared test cases from tests/*.json

use natsuzora::{Policy, PolicyItem, Partials, Template};
use serde::Deserialize;
use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;

#[derive(Debug, Deserialize)]
struct TestSuite {
    #[allow(dead_code)]
    description: String,
    tests: Vec<TestCase>,
}

#[derive(Debug, Deserialize)]
struct TestCase {
    name: String,
    #[serde(default)]
    template: Option<String>,
    /// The template as bytes (hex), for input that is not valid UTF-8.
    #[serde(default)]
    template_hex: Option<String>,
    data: serde_json::Value,
    /// Edits of the default policy (`tests/README.md`).
    #[serde(default)]
    policy: Option<serde_json::Map<String, serde_json::Value>>,
    #[serde(default)]
    expected: Option<String>,
    #[serde(default)]
    error: Option<String>,
    #[serde(default)]
    partials: Option<HashMap<String, String>>,
    /// The partials as bytes (hex).
    #[serde(default)]
    partials_hex: Option<HashMap<String, String>>,
}

fn from_hex(hex: &str) -> Vec<u8> {
    assert!(hex.len() % 2 == 0, "odd-length hex");
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).expect("invalid hex"))
        .collect()
}

fn template_bytes(case: &TestCase) -> Vec<u8> {
    match (&case.template, &case.template_hex) {
        (Some(t), None) => t.clone().into_bytes(),
        (None, Some(h)) => from_hex(h),
        _ => panic!(
            "Test '{}' needs exactly one of template, template_hex",
            case.name
        ),
    }
}

fn partial_bytes(case: &TestCase) -> Option<HashMap<String, Vec<u8>>> {
    match (&case.partials, &case.partials_hex) {
        (None, None) => None,
        (Some(p), None) => Some(
            p.iter()
                .map(|(k, v)| (k.clone(), v.clone().into_bytes()))
                .collect(),
        ),
        (None, Some(p)) => Some(p.iter().map(|(k, v)| (k.clone(), from_hex(v))).collect()),
        _ => panic!("Test '{}' has both partials and partials_hex", case.name),
    }
}

fn get_tests_dir() -> PathBuf {
    let manifest_dir = env!("CARGO_MANIFEST_DIR");
    PathBuf::from(manifest_dir)
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("tests")
}

fn load_test_suite(filename: &str) -> TestSuite {
    let path = get_tests_dir().join(filename);
    let content =
        fs::read_to_string(&path).unwrap_or_else(|_| panic!("Failed to read {}", path.display()));
    serde_json::from_str(&content).unwrap_or_else(|_| panic!("Failed to parse {filename}"))
}

fn setup_partials(partials: &HashMap<String, Vec<u8>>) -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("Failed to create temp dir");
    for (name, content) in partials {
        let segments: Vec<&str> = name.split('/').filter(|s| !s.is_empty()).collect();
        let mut path = dir.path().to_path_buf();
        for (i, seg) in segments.iter().enumerate() {
            if i == segments.len() - 1 {
                path.push(format!("_{seg}"));
            } else {
                path.push(seg);
            }
        }
        path.set_extension("ntzr");
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("Failed to create partial dir");
        }
        fs::write(&path, content).expect("Failed to write partial");
    }
    dir
}

fn names(edit: &serde_json::Value, key: &str) -> Vec<serde_json::Value> {
    edit.get(key).and_then(|v| v.as_array()).cloned().unwrap_or_default()
}

/// The case's policy: the default, with each item's names removed, then added.
fn policy_of(case: &TestCase) -> Policy {
    let mut p = Policy::default();
    let Some(edits) = &case.policy else { return p };
    for (item, edit) in edits {
        if item == "forbidden_element_attrs" {
            for v in names(edit, "remove") {
                p = p.allow_element_attr(v[0].as_str().unwrap(), v[1].as_str().unwrap());
            }
            for v in names(edit, "add") {
                p = p.forbid_element_attr(v[0].as_str().unwrap(), v[1].as_str().unwrap());
            }
            continue;
        }
        let item = match item.as_str() {
            "forbidden_attrs" => PolicyItem::ForbiddenAttrs,
            "forbidden_prefixes" => PolicyItem::ForbiddenPrefixes,
            "css_attrs" => PolicyItem::CssAttrs,
            "url_attrs" => PolicyItem::UrlAttrs,
            "url_parts" => PolicyItem::UrlParts,
            "schemes" => PolicyItem::Schemes,
            other => panic!("unknown policy item {other}"),
        };
        let strs = |k: &str| names(edit, k).iter().map(|v| v.as_str().unwrap().to_string()).collect::<Vec<_>>();
        let remove = strs("remove");
        let add = strs("add");
        p = p.remove(item, &remove.iter().map(String::as_str).collect::<Vec<_>>());
        p = p.add(item, &add.iter().map(String::as_str).collect::<Vec<_>>());
    }
    p
}

fn run_test_case(case: &TestCase) {
    let template = template_bytes(case);
    let policy = policy_of(case);
    let result = Template::parse_bytes_with_policy(&template, &policy).and_then(|template| match partial_bytes(case) {
        Some(partials) => {
            let dir = setup_partials(&partials);
            template
                .with_partials(&Partials::new(dir.path())?)
                .render(&case.data)
        }
        None => template.render(&case.data),
    });

    if let Some(expected) = &case.expected {
        match result {
            Ok(output) => assert_eq!(
                &output, expected,
                "Test '{}' failed: expected '{}', got '{}'",
                case.name, expected, output
            ),
            Err(e) => panic!(
                "Test '{}' should succeed with '{}', but got error: {:?}",
                case.name, expected, e
            ),
        }
    } else if let Some(error_type) = &case.error {
        match result {
            Ok(output) => panic!(
                "Test '{}' should fail with {}, but succeeded with '{}'",
                case.name, error_type, output
            ),
            Err(e) => {
                let error_name = format!("{e:?}");
                assert!(
                    error_name.contains(error_type) || error_type_matches(&e, error_type),
                    "Test '{}' expected error type '{}', got '{:?}'",
                    case.name,
                    error_type,
                    e
                );
            }
        }
    }
}

fn error_type_matches(e: &natsuzora::NatsuzoraError, expected: &str) -> bool {
    use natsuzora::NatsuzoraError::*;
    match (e, expected) {
        // SyntaxError matches any parse/lexer error (implementation detail)
        (ParseError(_), "SyntaxError" | "ParseError" | "LexerError") => true,
        (ParseError(e), "ReservedWordError") => e.kind == natsuzora::ParseErrorKind::ReservedWord,
        (UndefinedVariable { .. }, "UndefinedVariable") => true,
        (TypeError { .. }, "TypeError") => true,
        (TypeError { .. }, "NullValueError") => true,
        (TypeError { .. }, "EmptyStringError") => true,
        (ShadowingError { .. }, "ShadowingError") => true,
        (IncludeError { .. }, "IncludeError") => true,
        (ContextError { .. }, "ContextError") => true,
        // Errors inside a partial keep their type behind the trace wrapper
        (WithIncludeTrace { source, .. }, _) => error_type_matches(source, expected),
        _ => false,
    }
}

fn run_test_suite(filename: &str, skip_tests: &[&str]) {
    let suite = load_test_suite(filename);
    let mut passed = 0;
    let mut skipped = 0;

    for case in &suite.tests {
        if skip_tests.contains(&case.name.as_str()) {
            skipped += 1;
            continue;
        }
        run_test_case(case);
        passed += 1;
    }

    eprintln!("{filename}: {passed} tests passed, {skipped} skipped");
}

#[test]
fn test_invalid_utf8() {
    run_test_suite("invalid_utf8.json", &[]);
}

#[test]
fn test_basic() {
    run_test_suite("basic.json", &[]);
}

#[test]
fn test_stringify() {
    run_test_suite("stringify.json", &[]);
}

#[test]
fn test_errors() {
    run_test_suite("errors.json", &[]);
}

#[test]
fn test_if_block() {
    run_test_suite("if_block.json", &[]);
}

#[test]
fn test_each_block() {
    run_test_suite("each_block.json", &[]);
}

#[test]
fn test_truthiness() {
    run_test_suite("truthiness.json", &[]);
}

#[test]
fn test_unsecure() {
    run_test_suite("unsecure.json", &[]);
}

#[test]
fn test_comment() {
    run_test_suite("comment.json", &[]);
}

#[test]
fn test_whitespace_control() {
    run_test_suite("whitespace_control.json", &[]);
}

#[test]
fn test_include() {
    run_test_suite("include.json", &[]);
}

#[test]
fn test_delimiter_escape() {
    run_test_suite("delimiter_escape.json", &[]);
}

#[test]
fn test_unless_block() {
    run_test_suite("unless_block.json", &[]);
}

#[test]
fn test_block_errors() {
    run_test_suite("block_errors.json", &[]);
}

#[test]
fn test_edge_cases() {
    run_test_suite("edge_cases.json", &[]);
}

#[test]
fn test_context() {
    run_test_suite("context.json", &[]);
}
