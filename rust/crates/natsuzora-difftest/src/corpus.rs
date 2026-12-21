//! Cases read from files: JSONL (full enumeration, fixed corpus) and the
//! shared tests `tests/*.json`.

use std::path::Path;

use serde::Deserialize;

use crate::case::TestCase;

/// Reads one `TestCase` per non-empty line.
pub fn read_jsonl(path: &Path) -> Vec<TestCase> {
    let text = std::fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display()));
    text.lines()
        .filter(|l| !l.trim().is_empty())
        .enumerate()
        .map(|(i, l)| {
            serde_json::from_str(l)
                .unwrap_or_else(|e| panic!("{}:{}: invalid case: {e}", path.display(), i + 1))
        })
        .collect()
}

/// A case of `tests/*.json`.
#[derive(Debug, Deserialize)]
pub struct SharedCase {
    pub name: String,
    #[serde(default)]
    pub template: String,
    #[serde(default)]
    pub template_hex: Option<String>,
    #[serde(default = "empty_object")]
    pub data: serde_json::Value,
    #[serde(default)]
    pub partials: std::collections::BTreeMap<String, String>,
    #[serde(default)]
    pub partials_hex: std::collections::BTreeMap<String, String>,
    #[serde(default)]
    pub forbid: Option<serde_json::Value>,
    #[serde(default)]
    pub allow: Option<serde_json::Value>,
    pub expected: Option<String>,
    pub error: Option<String>,
}

fn empty_object() -> serde_json::Value {
    serde_json::json!({})
}

impl SharedCase {
    pub fn to_case(&self) -> TestCase {
        TestCase {
            template: self.template.clone(),
            template_hex: self.template_hex.clone(),
            data: self.data.clone(),
            partials: self.partials.clone(),
            partials_hex: self.partials_hex.clone(),
            forbid: self.forbid.clone(),
            allow: self.allow.clone(),
        }
    }
}

#[derive(Deserialize)]
#[serde(untagged)]
enum SharedFile {
    Wrapped { tests: Vec<SharedCase> },
    Bare(Vec<SharedCase>),
}

/// Reads the cases of one shared test file.
pub fn read_shared(path: &Path) -> Vec<SharedCase> {
    let text = std::fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display()));
    match serde_json::from_str(&text)
        .unwrap_or_else(|e| panic!("{}: invalid shared test file: {e}", path.display()))
    {
        SharedFile::Wrapped { tests } => tests,
        SharedFile::Bare(tests) => tests,
    }
}
