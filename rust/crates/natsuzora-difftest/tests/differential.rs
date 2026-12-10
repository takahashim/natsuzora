//! Differential property test: the Rust and Ruby implementations must
//! produce identical output (or the same canonical error type) for
//! every generated case. See `spec/difftest.md`.

use natsuzora_difftest::generator::test_case;
use natsuzora_difftest::runner::run_rust;
use natsuzora_difftest::worker::run_ruby;
use proptest::prelude::*;

proptest! {
    // 512 cases per run (spec/difftest.md); override with PROPTEST_CASES.
    #![proptest_config(ProptestConfig {
        cases: 512,
        .. ProptestConfig::default()
    })]

    #[test]
    fn ruby_and_rust_agree(case in test_case()) {
        let rust = run_rust(&case);
        let ruby = run_ruby(&case);
        prop_assert_eq!(
            &rust,
            &ruby,
            "implementations diverged\ncase: {}",
            serde_json::to_string_pretty(&case).unwrap()
        );
    }
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 512,
        .. ProptestConfig::default()
    })]

    /// The generated cases against the Lean worker (`spec/formal.md`).
    /// A no-op unless `NATSUZORA_DIFFTEST_LEAN_CMD` is set. The formal spec
    /// defines every input now, so an `unsupported` answer is a harness error.
    #[test]
    fn lean_agrees(case in test_case()) {
        use natsuzora_difftest::compare::{against_lean, LeanVerdict};
        if let Some(lean) = natsuzora_difftest::worker::run_lean(&case) {
            let rust = run_rust(&case);
            let ruby = run_ruby(&case);
            for (name, outcome) in [("rust", &rust), ("ruby", &ruby)] {
                prop_assert_eq!(
                    against_lean(outcome, &lean),
                    LeanVerdict::Agree,
                    "{} and Lean diverged\n{}: {:?}\nlean: {:?}\ncase: {}",
                    name, name, outcome, lean,
                    serde_json::to_string_pretty(&case).unwrap()
                );
            }
        }
    }
}
