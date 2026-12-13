//! Comparison rules (`spec/difftest.md`, `spec/formal.md`).

use crate::case::Outcome;

/// Rust and Ruby are compared as they are: the same output, or the same
/// canonical error type.
pub fn implementations_agree(rust: &Outcome, ruby: &Outcome) -> bool {
    rust == ruby
}

/// The formal spec has no `ReservedWordError` (spec.md §6 counts a
/// reserved word as a syntax error), so an implementation's
/// `ReservedWordError` is read as `ParseError` before it is compared
/// with the Lean worker.
pub fn for_lean(outcome: &Outcome) -> Outcome {
    match outcome {
        Outcome::Error(e) if e == "ReservedWordError" => Outcome::Error("ParseError".into()),
        other => other.clone(),
    }
}

/// Verdict of comparing an implementation with the Lean worker.
#[derive(Debug, PartialEq, Eq)]
pub enum LeanVerdict {
    Agree,
    Skipped,
    Diverged,
}

pub fn against_lean(implementation: &Outcome, lean: &Outcome) -> LeanVerdict {
    if *lean == Outcome::Unsupported {
        LeanVerdict::Skipped
    } else if for_lean(implementation) == for_lean(lean) {
        LeanVerdict::Agree
    } else {
        LeanVerdict::Diverged
    }
}

/// Maps the `error` of a shared test (`tests/*.json`) to the formal
/// spec's error name.
pub fn shared_error_to_formal(name: &str) -> Option<&'static str> {
    Some(match name {
        "SyntaxError" | "ParseError" | "ReservedWordError" => "ParseError",
        "UndefinedVariable" => "UndefinedVariable",
        "TypeError" | "NullValueError" | "EmptyStringError" => "TypeError",
        "ShadowingError" => "ShadowingError",
        "IncludeError" => "IncludeError",
        "ContextError" => "ContextError",
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reserved_word_reads_as_parse_error() {
        let imp = Outcome::Error("ReservedWordError".into());
        assert_eq!(
            against_lean(&imp, &Outcome::Error("ParseError".into())),
            LeanVerdict::Agree
        );
    }

    #[test]
    fn unsupported_is_skipped() {
        assert_eq!(
            against_lean(&Outcome::Output("x".into()), &Outcome::Unsupported),
            LeanVerdict::Skipped
        );
    }

    #[test]
    fn output_mismatch_diverges() {
        assert_eq!(
            against_lean(&Outcome::Output("x".into()), &Outcome::Output("y".into())),
            LeanVerdict::Diverged
        );
    }
}
