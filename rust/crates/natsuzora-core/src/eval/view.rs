//! The specification's view of the executable state: how the scopes, the
//! include stack and the parsed partials that the renderer holds read as
//! the `Env` that `spec.rs` evaluates in.

#[cfg(verus_only)]
use super::spec::*;
#[cfg(verus_only)]
use crate::html::*;
#[cfg(verus_only)]
use crate::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// The spec view of the executable scope stack (references are read through).
pub open spec fn ds<'a>(scopes: Seq<(&'a str, &'a Value<'a>)>) -> Seq<(Seq<char>, Value<'a>)> {
    Seq::new(scopes.len(), |i: int| (scopes[i].0@, *scopes[i].1))
}

/// The parsed partials the executable code holds, as the spec sees them.
pub open spec fn pview(ps: Seq<(&str, Option<&Nodes>)>) -> Seq<(Seq<char>, Option<SNodes>)> {
    Seq::new(ps.len(), |k: int| (ps[k].0@, match ps[k].1 {
        Some(n) => Some(view_nodes(*n)),
        None => None,
    }))
}

pub open spec fn sview(st: Seq<&str>) -> Seq<Seq<char>> {
    Seq::new(st.len(), |k: int| st[k]@)
}

/// The specification's environment for the executable state.
pub open spec fn env_of<'a>(
    root: Seq<(&'a str, Value<'a>)>,
    partials: Seq<(&str, Option<&Nodes>)>,
    scopes: Seq<(&'a str, &'a Value<'a>)>,
    stack: Seq<&str>,
) -> Env<'a> {
    Env { root, scopes: ds(scopes), partials: pview(partials), stack: sview(stack) }
}

/// What it means for an executable result to agree with the spec result:
/// the output is appended, and the context moves past it.
pub open spec fn agrees(
    spec_r: Result<Seq<char>, Error>,
    r: Result<(), Error>,
    old_out: Seq<char>,
    new_out: Seq<char>,
    old_h: Html,
    new_h: Html,
) -> bool {
    match r {
        Ok(()) => spec_r is Ok && new_out == old_out + spec_r->Ok_0
            && hwf(new_h) && hview(new_h) == html_feed(hview(old_h), spec_r->Ok_0),
        Err(e) => spec_r == Err::<Seq<char>, Error>(e),
    }
}

/// The environment a render starts in: no locals, nothing included yet.
pub open spec fn start_env<'a>(root: Seq<(&'a str, Value<'a>)>, partials: Seq<(Seq<char>, Option<SNodes>)>) -> Env<'a> {
    Env { root, scopes: Seq::empty(), partials, stack: Seq::empty() }
}

} // verus!
