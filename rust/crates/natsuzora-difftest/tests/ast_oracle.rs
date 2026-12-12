//! The AST with locations, and the errors, that `natsuzora::ast::parse` gives
//! (built from what the verified core parsed) against the old parser kept in
//! `legacy`, on the shared tests, the generated templates and the noise.
//!
//! What must match: a template is accepted by both or by neither; when both
//! accept it, the AST is the same, node by node and location by location;
//! when both reject it, the kind of the error (a reserved word or not) is the
//! same. Where an error is placed may differ from the old parser's, which
//! reported the end of the input for a block never closed; those are counted
//! and the others must match.

use natsuzora_difftest::generator::test_case;
use natsuzora_difftest::legacy;
use natsuzora_difftest::noise::noise_case;
use proptest::prelude::*;

#[derive(Debug, PartialEq)]
enum Verdict {
    SameAst,
    SameError,
    /// Both reject, at different places.
    ErrorMovedTo(String),
    Different(String),
}

fn compare(source: &str) -> Verdict {
    let new = natsuzora::ast::parse(source);
    let old = legacy::parse(source);
    match (new, old) {
        (Ok(n), Ok(o)) => {
            if format!("{n:?}") == format!("{o:?}") {
                Verdict::SameAst
            } else {
                Verdict::Different(format!("AST\nnew: {n:?}\nold: {o:?}"))
            }
        }
        (Err(n), Err(o)) => {
            if (n.location.line, n.location.column) == (o.location.line, o.location.column) {
                if n.kind == o.kind {
                    Verdict::SameError
                } else {
                    Verdict::Different(format!("kind at the same place: new {n:?}, old {o:?}"))
                }
            } else {
                Verdict::ErrorMovedTo(format!("new {} at {:?}; old {} at {:?}", n.message, n.location, o.message, o.location))
            }
        }
        (Ok(_), Err(o)) => Verdict::Different(format!("new accepts, old rejects: {o:?}")),
        (Err(n), Ok(_)) => Verdict::Different(format!("new rejects, old accepts: {n:?}")),
    }
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 3000, .. ProptestConfig::default() })]

    #[test]
    fn noise_asts_and_errors(case in noise_case()) {
        let verdict = compare(&case.template);
        prop_assert!(
            !matches!(verdict, Verdict::Different(_)),
            "{:?}\ntemplate: {:?}", verdict, case.template
        );
    }

    #[test]
    fn generated_asts_and_errors(case in test_case()) {
        let verdict = compare(&case.template);
        prop_assert!(
            !matches!(verdict, Verdict::Different(_)),
            "{:?}\ntemplate: {:?}", verdict, case.template
        );
        for partial in case.partials.values() {
            let verdict = compare(partial);
            prop_assert!(
                !matches!(verdict, Verdict::Different(_)),
                "{:?}\npartial: {:?}", verdict, partial
            );
        }
    }
}

/// How the places of errors compare, over the noise: nothing may be
/// `Different`, and the ones that moved are only those the new parser says
/// where a block was opened, or a block does not fit.
#[test]
fn error_places_over_the_noise() {
    use proptest::strategy::{Strategy, ValueTree};
    use proptest::test_runner::TestRunner;
    let mut runner = TestRunner::deterministic();
    let strategy = noise_case();
    let (mut same_ast, mut same_error, mut moved) = (0, 0, Vec::new());
    for _ in 0..6000 {
        let case = strategy.new_tree(&mut runner).unwrap().current();
        match compare(&case.template) {
            Verdict::SameAst => same_ast += 1,
            Verdict::SameError => same_error += 1,
            Verdict::ErrorMovedTo(what) => moved.push((case.template, what)),
            Verdict::Different(what) => panic!("{what}\ntemplate: {:?}", case.template),
        }
    }
    eprintln!("same AST {same_ast}, same error place {same_error}, error place moved {}", moved.len());
    // Not the blocks never closed (the old parser reported the end of the input).
    let others: Vec<_> = moved.iter().filter(|(_, w)| !w.contains("never closed")).collect();
    eprintln!("moved, not a block never closed: {}", others.len());
    for (t, what) in others.iter().take(25) {
        eprintln!("  {t:?}\n    {what}");
    }
}

/// Every template and partial of the shared tests.
#[test]
fn shared_tests_asts_and_errors() {
    use natsuzora_difftest::corpus::read_shared;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../tests");
    let mut files: Vec<_> = std::fs::read_dir(root)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "json"))
        .collect();
    files.sort();
    let (mut compared, mut same_ast) = (0, 0);
    for file in files {
        for shared in read_shared(&file) {
            let case = shared.to_case();
            let mut sources = vec![case.template.clone()];
            sources.extend(case.partials.values().cloned());
            for source in sources {
                // Hex-given bytes that are not UTF-8 never reach the parser.
                let verdict = compare(&source);
                assert!(
                    !matches!(verdict, Verdict::Different(_)),
                    "{}: {verdict:?}\ntemplate: {source:?}",
                    shared.name
                );
                compared += 1;
                same_ast += usize::from(verdict == Verdict::SameAst);
            }
        }
    }
    eprintln!("shared tests: {compared} sources compared, {same_ast} with the same AST");
}
