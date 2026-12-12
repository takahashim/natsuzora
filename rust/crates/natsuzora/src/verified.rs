//! The glue between this crate and the verified core (`natsuzora-core`).
//!
//! Templates are parsed and rendered by the core, whose parser and
//! evaluator are proved equal to the Lean specification. This crate keeps
//! its own renderer for the details of a runtime error (line and column, the
//! name of an undefined variable, the include trace). What is accepted, and the
//! kind of every error, is the core's.

use crate::ast::{Location, ParseError};
use crate::error::NatsuzoraError;
use crate::partials::{CoreEntry, CoreLoaded, Partials};
use std::sync::Arc;
use natsuzora_core::types::{Error, Node, Nodes};

pub(crate) type CoreNodes = Nodes;

/// The template as the core reads it, or `None` if it does not parse.
pub(crate) fn parse(source: &str) -> Option<CoreNodes> {
    natsuzora_core::parse::parse_chars(&natsuzora_core::parse::chars_of(source)).ok()
}

/// The names `include` tags in `nodes` give, at any depth, in order.
pub(crate) fn include_names(nodes: &Nodes) -> Vec<String> {
    fn walk(nodes: &Nodes, out: &mut Vec<String>) {
        let mut cursor = nodes;
        while let Nodes::Cons(head, tail) = cursor {
            match &**head {
                Node::Include(name, _) => out.push(name.clone()),
                Node::If(_, then_branch, else_branch) => {
                    walk(then_branch, out);
                    if let Some(branch) = else_branch {
                        walk(branch, out);
                    }
                }
                Node::Unless(_, body) | Node::Each(_, _, body) => walk(body, out),
                Node::Text(_) | Node::Var(..) | Node::Unsecure(_) => {}
            }
            cursor = tail;
        }
    }
    let mut out = Vec::new();
    walk(nodes, &mut out);
    out
}

/// A partial the template reaches: its name, and its parsed body (`None` if
/// the core does not parse it).
pub(crate) type Reached = (String, Option<Arc<CoreLoaded>>);

/// The reached partials as the core takes them.
pub(crate) fn borrowed(held: &[Reached]) -> Vec<(String, Option<&CoreNodes>)> {
    held.iter()
        .map(|(name, loaded)| (name.clone(), loaded.as_ref().map(|l| &l.tree)))
        .collect()
}

/// The partials a template can reach, by the names its `include` tags and
/// theirs give: each one the core parses, and each one it does not (`None`;
/// the core reports a parse error if it is evaluated). One that is not there
/// is left out, and the core reports an include error if it is evaluated.
pub(crate) fn reach(
    partials: &Partials,
    includes: &[String],
) -> Vec<Reached> {
    let mut found: Vec<Reached> = Vec::new();
    // Every name looked up, including those that are not there: a missing
    // partial named by several `include` tags is looked for once.
    let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut queue: Vec<String> = includes.to_vec();
    let mut next = 0;
    while next < queue.len() {
        let name = queue[next].clone();
        next += 1;
        if !seen.insert(name.clone()) {
            continue;
        }
        match partials.core_entry(&name) {
            CoreEntry::Loaded(loaded) => {
                queue.extend(loaded.includes.iter().cloned());
                found.push((name, Some(loaded)));
            }
            CoreEntry::Unparsable => found.push((name, None)),
            CoreEntry::Missing => {}
        }
    }
    found
}

/// The core's error class of an error of this crate.
pub(crate) fn kind_of(error: &NatsuzoraError) -> Error {
    match error {
        // The refusal of a checked template is not one of the core's classes; it is
        // never the error of this crate's renderer, which this maps.
        NatsuzoraError::ParseError(_) | NatsuzoraError::UnsecureNotAllowed { .. } => Error::Parse,
        NatsuzoraError::UndefinedVariable { .. } => Error::UndefinedVariable,
        NatsuzoraError::TypeError { .. } => Error::Type,
        NatsuzoraError::ShadowingError { .. } => Error::Shadowing,
        NatsuzoraError::IncludeError { .. } | NatsuzoraError::IoError(_) => Error::Include,
        NatsuzoraError::WithIncludeTrace { source, .. } => kind_of(source),
    }
}

/// An error of the core's class with no details, for when this crate's own
/// renderer cannot explain it (which the differential tests say does not
/// happen).
pub(crate) fn plain_error(kind: Error) -> NatsuzoraError {
    let start = Location::new(1, 1, 0);
    match kind {
        Error::Parse => NatsuzoraError::ParseError(ParseError::syntax(
            "syntax error in the template",
            start,
        )),
        Error::UndefinedVariable => NatsuzoraError::UndefinedVariable {
            message: "Undefined variable".to_string(),
            location: start,
        },
        Error::Type => NatsuzoraError::TypeError {
            message: "Type error".to_string(),
        },
        Error::Shadowing => NatsuzoraError::ShadowingError {
            name: String::new(),
            origin: "an outer scope".to_string(),
        },
        Error::Include => NatsuzoraError::IncludeError {
            message: "Include error".to_string(),
        },
    }
}
