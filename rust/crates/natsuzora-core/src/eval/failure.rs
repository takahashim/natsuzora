//! Where a render failed. The kind of an error is what is proved; this is
//! the extra the code records so that this crate can say where and why
//! (a line and column, the name that was not defined). It does not take
//! part in any specification: nothing is proved about it, and nothing that
//! is proved reads it.

use crate::types::*;
use vstd::prelude::*;

verus! {

/// The node that failed, and the names visible and the `include`s being
/// evaluated at that point.
pub struct Failure<'a> {
    pub node: &'a Node,
    pub scopes: Vec<(&'a str, &'a Value<'a>)>,
    pub stack: Vec<&'a str>,
}

/// An error, with where it happened if that was recorded.
pub struct Failed<'a> {
    pub kind: Error,
    pub at: Option<Failure<'a>>,
}

} // verus!
