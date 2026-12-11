//! Differential tests for Natsuzora Contract (`spec/contract-difftest.md`):
//! the shared tests, replayed JSONL cases, and generated cases are run with the
//! Rust implementation (in process), the Ruby worker, and the Lean worker
//! (when `NATSUZORA_CONTRACT_DIFFTEST_LEAN_CMD` is set).

use std::fs;
use std::path::Path;

use natsuzora_difftest::contract::{run_lean, run_ruby, run_rust, ContractCase, ContractOutcome};
use natsuzora_difftest::contract_generator::{case_from_seed, GenKind};
use proptest::prelude::*;

fn repo_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .expect("crate must live under <repo>/rust/crates/")
}

/// With `paths == false` only the verdict of a failed validation is compared
/// (which error comes first is unspecified when there are several).
fn view(outcome: ContractOutcome, paths: bool) -> ContractOutcome {
    match outcome {
        ContractOutcome::Invalid { .. } if !paths => ContractOutcome::Invalid { path: String::new() },
        other => other,
    }
}

/// Compares every implementation with the Rust result. `Err` describes a divergence.
fn check(case: &ContractCase, paths: bool) -> Result<ContractOutcome, String> {
    check_with(case, paths, true)
}

/// Like `check`; `lean: false` leaves out the Lean worker, which has no resource limits.
fn check_with(case: &ContractCase, paths: bool, lean: bool) -> Result<ContractOutcome, String> {
    let rust = view(run_rust(case), paths);
    let ruby = view(run_ruby(case), paths);
    if rust != ruby {
        return Err(format!(
            "Rust and Ruby diverge\n  case: {}\n  rust: {rust:?}\n  ruby: {ruby:?}",
            serde_json::to_string(case).unwrap()
        ));
    }
    if let Some(lean) = lean.then(|| run_lean(case)).flatten().map(|o| view(o, paths)) {
        if rust != lean {
            return Err(format!(
                "implementations and Lean diverge\n  case: {}\n  rust: {rust:?}\n  lean: {lean:?}",
                serde_json::to_string(case).unwrap()
            ));
        }
    }
    Ok(rust)
}

#[test]
fn shared_tests_agree_and_match_expectations() {
    let dir = repo_root().join("tests/contract");
    let mut failures = Vec::new();
    let mut total = 0;
    for entry in fs::read_dir(&dir).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().and_then(|e| e.to_str()) != Some("json") {
            continue;
        }
        let file: serde_json::Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
        for test in file["tests"].as_array().unwrap() {
            total += 1;
            let name = test["name"].as_str().unwrap();
            let target = test["target"].as_str().unwrap_or("current");
            let (case, expect_ok) = if let Some(hex) = test["schema_hex"].as_str() {
                let mut case = ContractCase::parse("");
                case.schema_hex = Some(hex.to_string());
                (case, test["should_parse"].as_bool().unwrap())
            } else if test.get("data").is_some() {
                (
                    ContractCase::validate(test["schema"].as_str().unwrap(), test["data"].clone(), target),
                    test["valid"].as_bool().unwrap(),
                )
            } else {
                (ContractCase::parse(test["schema"].as_str().unwrap()), test["should_parse"].as_bool().unwrap())
            };
            match check_with(&case, true, test["lean"].as_bool().unwrap_or(true)) {
                Err(e) => failures.push(format!("{name}: {e}")),
                Ok(outcome) => {
                    let ok = matches!(outcome, ContractOutcome::Document(_) | ContractOutcome::Valid);
                    if ok != expect_ok {
                        failures.push(format!("{name}: expected ok={expect_ok}, got {outcome:?}"));
                    } else if let (Some(path), ContractOutcome::Invalid { path: got }) = (test["error_path"].as_str(), &outcome) {
                        if path != got {
                            failures.push(format!("{name}: expected error path {path}, got {got}"));
                        }
                    }
                }
            }
        }
    }
    assert!(total > 0, "no shared tests found in {}", dir.display());
    assert!(failures.is_empty(), "{} of {total} shared tests failed:\n{}", failures.len(), failures.join("\n"));
}

/// Replays the cases of a JSONL file (`NATSUZORA_CONTRACT_DIFFTEST_CASES`).
#[test]
fn jsonl_cases_agree() {
    let Ok(path) = std::env::var("NATSUZORA_CONTRACT_DIFFTEST_CASES") else {
        return;
    };
    let mut failures = Vec::new();
    let mut total = 0;
    for line in fs::read_to_string(&path).unwrap().lines().filter(|l| !l.trim().is_empty()) {
        total += 1;
        let case: ContractCase = serde_json::from_str(line).unwrap();
        if let Err(e) = check(&case, false) {
            failures.push(e);
            if failures.len() >= 20 {
                break;
            }
        }
    }
    assert!(failures.is_empty(), "{} divergences in {total} cases:\n{}", failures.len(), failures.join("\n"));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(300))]

    /// Generated schemas that are valid by construction: parse and validate agree.
    #[test]
    fn generated_valid_schemas(seed in any::<u64>()) {
        let case = case_from_seed(seed, GenKind::Parse);
        prop_assert!(check(&case, true).is_ok(), "{}", check(&case, true).unwrap_err());
    }

    /// Schemas with a few characters changed: mostly parse errors, sometimes not.
    #[test]
    fn generated_mutated_schemas(seed in any::<u64>()) {
        let case = case_from_seed(seed, GenKind::ParseMutated);
        prop_assert!(check(&case, true).is_ok(), "{}", check(&case, true).unwrap_err());
    }

    /// Valid and wrong data against generated schemas, for both generations (verdict only).
    #[test]
    fn generated_validation(seed in any::<u64>()) {
        let case = case_from_seed(seed, GenKind::Validate);
        prop_assert!(check(&case, false).is_ok(), "{}", check(&case, false).unwrap_err());
    }

    /// Data with exactly one fault: the error path is compared too.
    #[test]
    fn generated_validation_single_fault(seed in any::<u64>()) {
        let case = case_from_seed(seed, GenKind::ValidateSingle);
        prop_assert!(check(&case, true).is_ok(), "{}", check(&case, true).unwrap_err());
    }
}
