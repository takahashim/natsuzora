//! The specification's view of the executable state: how the scopes, the
//! include stack and the parsed partials that the renderer holds read as
//! the `Env` that `spec.rs` evaluates in.

#[cfg(verus_only)]
use super::spec::*;
use crate::html::*;
use crate::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// The spec view of the executable scope stack (references are read through).
pub open spec fn ds<'a>(scopes: Seq<(&'a str, &'a Value<'a>)>) -> Seq<(Seq<char>, Value<'a>)> {
    Seq::new(scopes.len(), |i: int| (scopes[i].0@, *scopes[i].1))
}

/// A partial the executable code holds: its name, and if it parses, its body
/// with its annotations if the body is a partial in context (`partialOk`).
pub type PartialRef<'p> = (&'p str, Option<(&'p Nodes, Option<&'p Vec<Ann>>)>);

/// The parsed partials the executable code holds, as the spec sees them.
pub open spec fn pview(ps: Seq<PartialRef>) -> Seq<(Seq<char>, Option<SNodes>)> {
    Seq::new(ps.len(), |k: int| (ps[k].0@, match ps[k].1 {
        Some(n) => Some(view_nodes(*n.0)),
        None => None,
    }))
}

/// The annotations the partials carry are their analysis's (`partialOk`).
pub open spec fn partials_ok(p: SPolicy, ps: Seq<PartialRef>) -> bool {
    forall|k: int| 0 <= k < ps.len() ==> match (#[trigger] ps[k]).1 {
        Some(n) => (n.1 is Some) == partial_ok(p, view_nodes(*n.0))
            && (n.1 is Some ==> ann_list_ok(p, SHtml::Data, view_nodes(*n.0), n.1->Some_0@, 0)),
        None => true,
    }
}

pub open spec fn sview(st: Seq<&str>) -> Seq<Seq<char>> {
    Seq::new(st.len(), |k: int| st[k]@)
}

/// The specification's environment for the executable state.
pub open spec fn env_of<'a>(
    root: Seq<(&'a str, Value<'a>)>,
    partials: Seq<PartialRef>,
    scopes: Seq<(&'a str, &'a Value<'a>)>,
    stack: Seq<&str>,
    policy: SPolicy,
) -> Env<'a> {
    Env { root, scopes: ds(scopes), partials: pview(partials), stack: sview(stack), policy }
}

/// What it means for an executable result to agree with the spec result:
/// the output is appended.
pub open spec fn agrees(
    spec_r: Result<Seq<char>, Error>,
    r: Result<(), Error>,
    old_out: Seq<char>,
    new_out: Seq<char>,
) -> bool {
    match r {
        Ok(()) => spec_r is Ok && new_out == old_out + spec_r->Ok_0,
        Err(e) => spec_r == Err::<Seq<char>, Error>(e),
    }
}

/// The environment a render starts in: no locals, nothing included yet.
pub open spec fn start_env<'a>(
    root: Seq<(&'a str, Value<'a>)>,
    partials: Seq<(Seq<char>, Option<SNodes>)>,
    policy: SPolicy,
) -> Env<'a> {
    Env { root, scopes: Seq::empty(), partials, stack: Seq::empty(), policy }
}

} // verus!
