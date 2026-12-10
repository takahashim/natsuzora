//! Checks against the Lean worker (`spec/formal.md`). Every test here is
//! a no-op unless `NATSUZORA_DIFFTEST_LEAN_CMD` is set.

use std::path::{Path, PathBuf};

use natsuzora_difftest::compare::{against_lean, for_lean, shared_error_to_formal, LeanVerdict};
use natsuzora_difftest::corpus::{read_jsonl, read_shared};
use natsuzora_difftest::runner::run_rust;
use natsuzora_difftest::worker::{run_lean, run_ruby};
use natsuzora_difftest::{Outcome, TestCase};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .unwrap()
        .to_path_buf()
}

fn lean_enabled() -> bool {
    std::env::var_os("NATSUZORA_DIFFTEST_LEAN_CMD").is_some()
}

#[derive(Default)]
struct Tally {
    agreed: usize,
    skipped: usize,
    failures: Vec<String>,
}

impl Tally {
    fn report(&self, what: &str) {
        eprintln!(
            "{what}: {} agreed, {} skipped (unsupported), {} diverged",
            self.agreed,
            self.skipped,
            self.failures.len()
        );
        assert!(
            self.failures.is_empty(),
            "{}",
            self.failures.join("\n---\n")
        );
    }
}

/// The shared tests `tests/*.json` against the Lean worker.
#[test]
fn shared_tests_against_lean() {
    if !lean_enabled() {
        return;
    }
    let mut tally = Tally::default();
    let mut files: Vec<_> = std::fs::read_dir(repo_root().join("tests"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "json"))
        .collect();
    files.sort();
    for file in files {
        for shared in read_shared(&file) {
            let expected = match (&shared.expected, &shared.error) {
                (Some(out), _) => Outcome::Output(out.clone()),
                (None, Some(err)) => Outcome::Error(
                    shared_error_to_formal(err)
                        .unwrap_or_else(|| panic!("unknown error name {err}"))
                        .to_string(),
                ),
                _ => panic!("{}: neither expected nor error", shared.name),
            };
            let lean = run_lean(&shared.to_case()).expect("Lean worker enabled");
            if lean == Outcome::Unsupported {
                tally.skipped += 1;
            } else if for_lean(&lean) == expected {
                tally.agreed += 1;
            } else {
                tally.failures.push(format!(
                    "{} / {}\n  expected: {expected:?}\n  lean:     {lean:?}",
                    file.file_name().unwrap().to_string_lossy(),
                    shared.name
                ));
            }
        }
    }
    tally.report("shared tests vs Lean");
}

/// JSONL cases (`NATSUZORA_DIFFTEST_CASES`, or `tests/difftest-corpus/*.jsonl`):
/// Rust, Ruby and Lean must agree.
#[test]
fn jsonl_cases_agree() {
    if !lean_enabled() {
        return;
    }
    let paths: Vec<PathBuf> = match std::env::var("NATSUZORA_DIFFTEST_CASES") {
        Ok(p) => vec![PathBuf::from(p)],
        Err(_) => {
            let dir = repo_root().join("tests/difftest-corpus");
            match std::fs::read_dir(dir) {
                Ok(rd) => rd
                    .map(|e| e.unwrap().path())
                    .filter(|p| p.extension().is_some_and(|e| e == "jsonl"))
                    .collect(),
                Err(_) => Vec::new(),
            }
        }
    };
    let mut tally = Tally::default();
    for path in paths {
        for case in read_jsonl(&path) {
            check_case(&case, &mut tally);
        }
    }
    tally.report("jsonl cases");
}

fn check_case(case: &TestCase, tally: &mut Tally) {
    let rust = run_rust(case);
    let ruby = run_ruby(case);
    let lean = run_lean(case).expect("Lean worker enabled");
    let describe = |why: &str| {
        format!(
            "{why}\n  case: {}\n  rust: {rust:?}\n  ruby: {ruby:?}\n  lean: {lean:?}",
            serde_json::to_string(case).unwrap()
        )
    };
    if rust != ruby {
        tally.failures.push(describe("rust and ruby diverge"));
        return;
    }
    match against_lean(&rust, &lean) {
        LeanVerdict::Agree => tally.agreed += 1,
        LeanVerdict::Skipped => tally.skipped += 1,
        LeanVerdict::Diverged => tally.failures.push(describe("lean diverges")),
    }
}
