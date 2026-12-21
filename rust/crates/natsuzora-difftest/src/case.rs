//! Test case and outcome types shared by the runner and the worker client.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

/// One differential test case: a template, its input data, and the
/// partial templates referenced by `{[!include ...]}` tags.
///
/// Construct generated cases via `TestCase::from_nodes` (see
/// `crate::ast`); `Deserialize` is for replaying saved cases.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TestCase {
    pub template: String,
    /// The template as bytes (hex), for input that is not valid UTF-8
    /// (`tests/README.md`). When present it replaces `template`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub template_hex: Option<String>,
    pub data: serde_json::Value,
    #[serde(default)]
    pub partials: BTreeMap<String, String>,
    /// Partials as bytes (hex). A name here replaces the same name in `partials`.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub partials_hex: BTreeMap<String, String>,
    /// The attributes forbidden in addition (`forbid`, `tests/README.md`), as in the shared tests.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub forbid: Option<serde_json::Value>,
    /// The `data-` attributes not read as script attributes (`allow`, `tests/README.md`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub allow: Option<serde_json::Value>,
}

/// Decodes a hex string (two digits per byte).
pub fn from_hex(hex: &str) -> Vec<u8> {
    assert!(hex.len() % 2 == 0, "odd-length hex");
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).expect("invalid hex"))
        .collect()
}

impl TestCase {
    /// The template as bytes.
    pub fn template_bytes(&self) -> Vec<u8> {
        match &self.template_hex {
            Some(h) => from_hex(h),
            None => self.template.clone().into_bytes(),
        }
    }

    /// The partials as bytes.
    pub fn partial_bytes(&self) -> BTreeMap<String, Vec<u8>> {
        let mut out: BTreeMap<String, Vec<u8>> = self
            .partials
            .iter()
            .map(|(k, v)| (k.clone(), v.clone().into_bytes()))
            .collect();
        for (k, v) in &self.partials_hex {
            out.insert(k.clone(), from_hex(v));
        }
        out
    }
}

/// Result of rendering a case with one implementation, normalized for
/// comparison: either the output string or a canonical error type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Output(String),
    Error(String),
    /// The worker does not define this input yet (Lean worker only,
    /// `spec/formal.md`).
    Unsupported,
}
