//! The verified core (`natsuzora-core`) against the other implementations,
//! on generated cases and on the shared tests (`spec/difftest.md`).
//!
//! The core's specification is a port of the Lean reference, so a
//! divergence here is a bug in the port, in the harness, or in the other
//! implementation.

use natsuzora_difftest::compare::{against_lean, LeanVerdict};
use natsuzora_difftest::generator::test_case;
use natsuzora_difftest::noise::noise_case;
use natsuzora_difftest::runner::{run_core, run_rust};
use natsuzora_difftest::worker::{run_lean, run_ruby};
use proptest::prelude::*;

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 512,
        .. ProptestConfig::default()
    })]

    /// The core and the Rust implementation agree (a reserved-word error
    /// reads as a syntax error, as for Lean).
    #[test]
    fn core_agrees_with_rust(case in test_case()) {
        let core = run_core(&case);
        let rust = run_rust(&case);
        prop_assert_eq!(
            against_lean(&core, &rust),
            LeanVerdict::Agree,
            "core and rust diverged\ncore: {:?}\nrust: {:?}\ncase: {}",
            core, rust,
            serde_json::to_string_pretty(&case).unwrap()
        );
    }

    /// The core and the Ruby implementation agree.
    #[test]
    fn core_agrees_with_ruby(case in test_case()) {
        let core = run_core(&case);
        let ruby = run_ruby(&case);
        prop_assert_eq!(
            against_lean(&core, &ruby),
            LeanVerdict::Agree,
            "core and ruby diverged\ncore: {:?}\nruby: {:?}\ncase: {}",
            core, ruby,
            serde_json::to_string_pretty(&case).unwrap()
        );
    }

    /// The core and the Lean worker agree. A no-op unless
    /// `NATSUZORA_DIFFTEST_LEAN_CMD` is set.
    #[test]
    fn core_agrees_with_lean(case in test_case()) {
        if let Some(lean) = run_lean(&case) {
            let core = run_core(&case);
            prop_assert_eq!(
                against_lean(&core, &lean),
                LeanVerdict::Agree,
                "core and lean diverged\ncore: {:?}\nlean: {:?}\ncase: {}",
                core, lean,
                serde_json::to_string_pretty(&case).unwrap()
            );
        }
    }
}

/// Every shared test (`tests/*.json`, hex-byte cases and non-integer data
/// included) against the core.
#[test]
fn shared_tests_against_core() {
    use natsuzora_difftest::compare::shared_error_to_formal;
    use natsuzora_difftest::corpus::read_shared;
    use natsuzora_difftest::Outcome;

    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../tests");
    let mut files: Vec<_> = std::fs::read_dir(root)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "json"))
        .collect();
    files.sort();
    let (mut run, mut failures) = (0, Vec::new());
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
            let got = run_core(&shared.to_case());
            run += 1;
            if natsuzora_difftest::compare::for_lean(&got) != expected {
                failures.push(format!(
                    "{} / {}\n  expected: {expected:?}\n  core:     {got:?}",
                    file.file_name().unwrap().to_string_lossy(),
                    shared.name
                ));
            }
        }
    }
    eprintln!("shared tests vs core: {run} run, {} failed", failures.len());
    assert!(failures.is_empty(), "{}", failures.join("\n---\n"));
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 2000,
        .. ProptestConfig::default()
    })]

    #[test]
    fn noise_core_agrees_with_rust(case in noise_case()) {
        let core = run_core(&case);
        let rust = run_rust(&case);
        prop_assert_eq!(
            against_lean(&core, &rust),
            LeanVerdict::Agree,
            "core and rust diverged\ncore: {:?}\nrust: {:?}\ntemplate: {:?}\npartials: {:?}",
            core, rust, case.template, case.partials
        );
    }

    #[test]
    fn noise_core_agrees_with_ruby(case in noise_case()) {
        let core = run_core(&case);
        let ruby = run_ruby(&case);
        prop_assert_eq!(
            against_lean(&core, &ruby),
            LeanVerdict::Agree,
            "core and ruby diverged\ncore: {:?}\nruby: {:?}\ntemplate: {:?}\npartials: {:?}",
            core, ruby, case.template, case.partials
        );
    }

    #[test]
    fn noise_core_agrees_with_lean(case in noise_case()) {
        if let Some(lean) = run_lean(&case) {
            let core = run_core(&case);
            prop_assert_eq!(
                against_lean(&core, &lean),
                LeanVerdict::Agree,
                "core and lean diverged\ncore: {:?}\nlean: {:?}\ntemplate: {:?}\npartials: {:?}",
                core, lean, case.template, case.partials
            );
        }
    }
}

/// The noise reaches successful renders and every kind of error, not only
/// syntax errors.
#[test]
fn noise_is_diverse() {
    use proptest::strategy::{Strategy, ValueTree};
    use proptest::test_runner::TestRunner;
    use std::collections::BTreeMap;

    let mut runner = TestRunner::deterministic();
    let strategy = noise_case();
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    for _ in 0..4000 {
        let case = strategy.new_tree(&mut runner).unwrap().current();
        let key = match run_core(&case) {
            natsuzora_difftest::Outcome::Output(_) => "ok".to_string(),
            natsuzora_difftest::Outcome::Error(e) => e,
            natsuzora_difftest::Outcome::Unsupported => "unsupported".to_string(),
        };
        *seen.entry(key).or_default() += 1;
    }
    eprintln!("noise outcomes: {seen:?}");
    assert!(seen.get("ok").copied().unwrap_or(0) >= 100, "{seen:?}");
    for kind in ["ParseError", "UndefinedVariable", "TypeError", "IncludeError"] {
        assert!(seen.get(kind).copied().unwrap_or(0) >= 5, "{kind} too rare: {seen:?}");
    }
}

/// Every sequence of up to `max` of these pieces, as a template, against the
/// Lean worker: the core accepts and rejects the same templates, and gives the
/// same result. Returns how many it compared, and how many were read as templates.
fn enumerate_against_lean(pieces: &[&str], max: u32) -> (u64, u64) {
    use natsuzora_difftest::{Outcome, TestCase};
    let data = serde_json::json!({"a": "x", "x": 1, "y": [1, 2], "z": {"x": "b"}});
    let (mut seen, mut accepted) = (0u64, 0u64);
    for len in 0..=max {
        let mut digits = vec![0usize; len as usize];
        loop {
            let template: String = digits.iter().map(|&i| pieces[i]).collect();
            let case = TestCase {
                template: template.clone(),
                template_hex: None,
                data: data.clone(),
                partials: Default::default(),
                partials_hex: Default::default(),
                forbid: None,
                allow: None,
            };
            let Some(lean) = run_lean(&case) else {
                eprintln!("no Lean worker (NATSUZORA_DIFFTEST_LEAN_CMD): nothing compared");
                return (0, 0);
            };
            let core = run_core(&case);
            seen += 1;
            accepted += u64::from(core != Outcome::Error("ParseError".into()));
            assert_eq!(
                against_lean(&core, &lean),
                LeanVerdict::Agree,
                "core and lean diverged on {template:?}\ncore: {core:?}\nlean: {lean:?}"
            );
            // The next sequence of this length.
            let mut k = digits.len();
            let mut carried = true;
            while k > 0 {
                k -= 1;
                digits[k] += 1;
                if digits[k] < pieces.len() {
                    carried = false;
                    break;
                }
                digits[k] = 0;
            }
            if carried {
                break;
            }
        }
    }
    (seen, accepted)
}

/// The lexical and grammar rules of the Lean development accept the same
/// strings as the grammar of `bnf.md` (`bnf_language_eq`), and its worker gives
/// their result; this is that, for the code, on every string an alphabet makes.
/// An `#[ignore]` test: run it with `NATSUZORA_DIFFTEST_LEAN_CMD` set and
/// `--ignored` (the length with `NATSUZORA_ENUM_LEN`, 6 by default).
#[test]
#[ignore]
fn every_short_string_agrees_with_lean() {
    let max: u32 = std::env::var("NATSUZORA_ENUM_LEN").ok().and_then(|v| v.parse().ok()).unwrap_or(6);
    let chars: Vec<String> = "{[]}-% a".chars().map(String::from).collect();
    let pieces: Vec<&str> = chars.iter().map(String::as_str).collect();
    let (seen, accepted) = enumerate_against_lean(&pieces, max);
    eprintln!("{seen} strings of characters compared with Lean, {accepted} read as templates");
}

/// The same, over pieces of tags, so that the tags are met more than the text.
#[test]
#[ignore]
fn every_short_run_of_tag_pieces_agrees_with_lean() {
    let max: u32 = std::env::var("NATSUZORA_ENUM_PIECES").ok().and_then(|v| v.parse().ok()).unwrap_or(5);
    let pieces = [
        "{[", "]}", " ", "#if", "/if", "#else", "x", ".", "?", "!", "-", "#each", "as", "%",
        "!include", "/p", "=", "!unsecure",
    ];
    let (seen, accepted) = enumerate_against_lean(&pieces, max);
    eprintln!("{seen} runs of pieces compared with Lean, {accepted} read as templates");
}

/// The generated cases reach the output context's checks (spec 4.7): some
/// are refused for where an interpolation is, and some pass through an
/// attribute value.
#[test]
fn generated_cases_reach_context_errors() {
    use proptest::strategy::{Strategy, ValueTree};
    use proptest::test_runner::TestRunner;

    let mut runner = TestRunner::deterministic();
    let strategy = test_case();
    let (mut context, mut in_attr_ok) = (0, 0);
    for _ in 0..2000 {
        let case = strategy.new_tree(&mut runner).unwrap().current();
        match run_core(&case) {
            natsuzora_difftest::Outcome::Error(e) if e == "ContextError" => context += 1,
            natsuzora_difftest::Outcome::Output(out) if out.contains("=\"") => in_attr_ok += 1,
            _ => {}
        }
    }
    eprintln!("context errors: {context}, rendered with an attribute: {in_attr_ok}");
    assert!(context >= 10, "{context}");
    assert!(in_attr_ok >= 20, "{in_attr_ok}");
}
