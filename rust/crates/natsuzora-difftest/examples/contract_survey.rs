//! Survey of divergences between the Rust and Ruby Contract implementations (and Lean, with
//! `NATSUZORA_CONTRACT_DIFFTEST_LEAN_CMD`):
//! runs generated cases and prints, for each class of divergence, a few
//! examples. Usage: cargo run -q -p natsuzora-difftest --example contract_survey [N]

use std::collections::BTreeMap;

use natsuzora_difftest::contract::{run_lean, run_ruby, run_rust, ContractOutcome};
use natsuzora_difftest::contract_generator::{case_from_seed, GenKind};

fn class(o: &ContractOutcome) -> String {
    match o {
        ContractOutcome::Document(_) => "Document".into(),
        ContractOutcome::Valid => "Valid".into(),
        ContractOutcome::ParseError => "ParseError".into(),
        ContractOutcome::Invalid { path } => format!("Invalid({})", if path == "$" || path.is_empty() { path.as_str() } else { "path" }),
    }
}

fn strip(o: ContractOutcome) -> ContractOutcome {
    match o {
        ContractOutcome::Invalid { .. } => ContractOutcome::Invalid { path: String::new() },
        other => other,
    }
}

fn main() {
    let n: u64 = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(2000);
    let mut groups: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut total = 0;
    for (kind, name) in [(GenKind::Parse, "parse"), (GenKind::ParseMutated, "mutated"), (GenKind::Validate, "validate"), (GenKind::ValidateSingle, "single")] {
        for seed in 0..n {
            let case = case_from_seed(seed.wrapping_mul(0x9E37_79B9), kind);
            let a = run_rust(&case);
            let b = run_ruby(&case);
            total += 1;
            let lean = run_lean(&case);
            let (a, b) = if name == "validate" { (strip(a), strip(b)) } else { (a, b) };
            if let Some(c) = lean {
                let c = if name == "validate" { strip(c) } else { c };
                if c != a {
                    let key = format!("{name}: rust={} lean={}", class(&a), class(&c));
                    let entry = groups.entry(key).or_default();
                    if entry.len() < 3 {
                        entry.push(format!("{}\n    rust: {a:?}\n    lean: {c:?}", serde_json::to_string(&case).unwrap()));
                    }
                }
            }
            if a != b {
                let key = format!("{name}: rust={} ruby={}", class(&a), class(&b));
                let entry = groups.entry(key).or_default();
                if entry.len() < 3 {
                    entry.push(format!("{}\n    rust: {a:?}\n    ruby: {b:?}", serde_json::to_string(&case).unwrap()));
                }
            }
        }
    }
    println!("{total} cases");
    for (key, examples) in &groups {
        println!("\n== {key}");
        for e in examples {
            println!("  {e}");
        }
    }
}
