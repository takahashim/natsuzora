//! Differential testing for Natsuzora Contract (`spec/contract-difftest.md`):
//! cases, normalized outcomes, the in-process Rust runner and the clients of
//! the Ruby and Lean workers.

use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::{Mutex, OnceLock};

use natsuzora_contract as nc;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use crate::worker::{repo_root, ExternalWorker};

/// One case: a schema, and for `validate` the data and the target generation.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ContractCase {
    pub schema: String,
    /// The schema as bytes (hex), for input that is not valid UTF-8. When
    /// present it replaces `schema`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub schema_hex: Option<String>,
    /// `None` is a `parse` case; `Some` is a `validate` case.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub data: Option<Value>,
    /// `current` (default) or `next`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target: Option<String>,
}

impl ContractCase {
    pub fn parse(schema: impl Into<String>) -> Self {
        ContractCase {
            schema: schema.into(),
            schema_hex: None,
            data: None,
            target: None,
        }
    }

    pub fn validate(schema: impl Into<String>, data: Value, target: &str) -> Self {
        ContractCase {
            schema: schema.into(),
            schema_hex: None,
            data: Some(data),
            target: if target == "current" {
                None
            } else {
                Some(target.to_string())
            },
        }
    }

    /// A `parse` case for a schema given as bytes.
    pub fn parse_bytes(bytes: &[u8]) -> Self {
        let mut case = ContractCase::parse("");
        case.schema_hex = Some(bytes.iter().map(|b| format!("{b:02x}")).collect());
        case
    }

    /// The schema as bytes.
    pub fn schema_bytes(&self) -> Vec<u8> {
        match &self.schema_hex {
            Some(hex) => (0..hex.len())
                .step_by(2)
                .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).expect("invalid hex"))
                .collect(),
            None => self.schema.clone().into_bytes(),
        }
    }

    fn request(&self) -> Value {
        serde_json::to_value(self).expect("case serializes")
    }
}

/// Normalized result of one case.
#[derive(Clone, Debug, PartialEq)]
pub enum ContractOutcome {
    /// `parse` succeeded: the normalized document.
    Document(Value),
    /// `validate` succeeded.
    Valid,
    ParseError,
    Invalid { path: String },
}

/// `required` is a set: sort it everywhere. Object key order is ignored by
/// `serde_json::Value` equality.
pub fn normalize(value: &mut Value) {
    match value {
        Value::Object(map) => {
            if let Some(Value::Array(required)) = map.get_mut("required") {
                required.sort_by(|a, b| a.as_str().cmp(&b.as_str()));
            }
            for v in map.values_mut() {
                normalize(v);
            }
        }
        Value::Array(items) => items.iter_mut().for_each(normalize),
        _ => {}
    }
}

fn document_json(file: &nc::ContractFileWithDiff) -> Value {
    let types: serde_json::Map<String, Value> = file
        .types
        .iter()
        .map(|(name, t)| {
            (
                name.clone(),
                json!({
                    "marker": serde_json::to_value(t.marker).unwrap(),
                    "contract": serde_json::to_value(&t.contract).unwrap(),
                    "next": serde_json::to_value(&t.next_contract).unwrap(),
                }),
            )
        })
        .collect();
    let fields: serde_json::Map<String, Value> = file
        .fields
        .iter()
        .map(|(name, f)| {
            (
                name.clone(),
                json!({
                    "marker": serde_json::to_value(f.marker).unwrap(),
                    "current": serde_json::to_value(&f.current_type).unwrap(),
                    "next": serde_json::to_value(&f.next_type).unwrap(),
                }),
            )
        })
        .collect();
    json!({ "types": types, "fields": fields })
}

/// Runs a case with the Rust implementation, in process.
pub fn run_rust(case: &ContractCase) -> ContractOutcome {
    let file = match nc::parse_file_with_diff_bytes(&case.schema_bytes()) {
        Ok(file) => file,
        Err(_) => return ContractOutcome::ParseError,
    };
    match &case.data {
        None => {
            let mut doc = document_json(&file);
            normalize(&mut doc);
            ContractOutcome::Document(doc)
        }
        Some(data) => {
            let target = match case.target.as_deref() {
                Some("next") => nc::ValidationTarget::Next,
                _ => nc::ValidationTarget::Current,
            };
            match nc::validate_with_target(&file, data, target) {
                Ok(()) => ContractOutcome::Valid,
                Err(e) => ContractOutcome::Invalid { path: e.path },
            }
        }
    }
}

fn outcome_of(response: &Value) -> ContractOutcome {
    if response["ok"] == json!(true) {
        return match response.get("document") {
            Some(doc) => {
                let mut doc = doc.clone();
                normalize(&mut doc);
                ContractOutcome::Document(doc)
            }
            None => ContractOutcome::Valid,
        };
    }
    match response["error"].as_str() {
        Some("ParseError") => ContractOutcome::ParseError,
        Some("ValidationError") => ContractOutcome::Invalid {
            path: response["path"].as_str().unwrap_or("").to_string(),
        },
        other => panic!("worker returned an unknown error type {other:?}: {response}"),
    }
}

fn command_from_env(var: &str) -> Option<Command> {
    let cmdline = std::env::var(var).ok()?;
    let mut parts = cmdline.split_whitespace();
    let mut cmd = Command::new(parts.next()?);
    cmd.args(parts).current_dir(repo_root());
    Some(cmd)
}

fn ruby_command() -> Command {
    command_from_env("NATSUZORA_CONTRACT_DIFFTEST_RUBY_CMD").unwrap_or_else(|| {
        let mut cmd = Command::new("bundle");
        cmd.args(["exec", "ruby", "-Ilib", "exe/natsuzora-contract-difftest-worker"])
            .current_dir(PathBuf::from(repo_root()).join("ruby"));
        cmd
    })
}

/// Runs a case with the shared Ruby worker.
pub fn run_ruby(case: &ContractCase) -> ContractOutcome {
    static WORKER: OnceLock<Mutex<ExternalWorker>> = OnceLock::new();
    let mut worker = WORKER
        .get_or_init(|| {
            let mut cmd = ruby_command();
            cmd.stdin(Stdio::piped()).stdout(Stdio::piped());
            Mutex::new(ExternalWorker::spawn("Ruby contract", cmd))
        })
        .lock()
        .expect("Ruby contract worker mutex poisoned");
    outcome_of(&worker.exchange(case.request()))
}

/// Runs a case with the Lean worker; `None` when
/// `NATSUZORA_CONTRACT_DIFFTEST_LEAN_CMD` is not set.
pub fn run_lean(case: &ContractCase) -> Option<ContractOutcome> {
    static WORKER: OnceLock<Option<Mutex<ExternalWorker>>> = OnceLock::new();
    let worker = WORKER
        .get_or_init(|| {
            command_from_env("NATSUZORA_CONTRACT_DIFFTEST_LEAN_CMD")
                .map(|cmd| Mutex::new(ExternalWorker::spawn("Lean contract", cmd)))
        })
        .as_ref()?;
    let mut worker = worker.lock().expect("Lean contract worker mutex poisoned");
    Some(outcome_of(&worker.exchange(case.request())))
}
