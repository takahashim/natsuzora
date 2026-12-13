//! The audit behind checked templates: no `unsecure` output anywhere in a
//! template, or in the partials it can reach.
//!
//! With that, the Lean `xss_safe` theorem (`proofs/xss.rs`) says that every `<`, `>`,
//! `"` and `'` in the output was written in the template or in a partial: no
//! character of the data reaches the output unescaped. `render_checked`
//! states it for the code that runs.

use crate::api::render_prepared_detailed;
#[cfg(verus_only)]
use crate::data::*;
use crate::eval::*;
use crate::html::*;
use crate::types::*;
#[cfg(verus_only)]
use crate::proofs::xss::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// `no_unsecure_node`, executable: the node and what is inside it have no
/// `unsecure` output, in any branch.
pub fn audit_node(n: &Node) -> (r: bool)
    ensures r == no_unsecure_node(view_node(*n)),
    decreases *n, 2int,
{
    match n {
        Node::Unsecure(_) => false,
        Node::If(_, t, e) => {
            if !audit_nodes(&**t) {
                return false;
            }
            match e {
                Some(b) => audit_nodes(&**b),
                None => true,
            }
        }
        Node::Unless(_, b) => audit_nodes(&**b),
        Node::Each(_, _, b) => audit_nodes(&**b),
        _ => true,
    }
}

/// `no_unsecure_nodes`, executable, one node after the other (a long list
/// must not use a stack frame for each node).
pub fn audit_nodes(ns: &Nodes) -> (r: bool)
    ensures r == no_unsecure_nodes(view_nodes(*ns)),
    decreases *ns, 0int,
{
    let mut cur: &Nodes = ns;
    loop
        invariant
            *cur == *ns || decreases_to!(*ns => *cur),
            no_unsecure_nodes(view_nodes(*ns)) == no_unsecure_nodes(view_nodes(*cur)),
        decreases *cur,
    {
        match cur {
            Nodes::Nil => {
                proof {
                    reveal_with_fuel(no_unsecure_nodes, 2);
                    reveal_with_fuel(view_nodes, 2);
                }
                return true;
            }
            Nodes::Cons(h, t) => {
                proof {
                    reveal_with_fuel(no_unsecure_nodes, 2);
                    reveal_with_fuel(view_nodes, 2);
                    assert(decreases_to!(*cur => **h));
                    assert(decreases_to!(*ns => **h));
                    assert(decreases_to!(*cur => **t));
                    assert(decreases_to!(*ns => **t));
                }
                if !audit_node(&**h) {
                    return false;
                }
                cur = &**t;
            }
        }
    }
}

/// The first partial that parses and has `unsecure` output, if there is one.
/// `None` is `partials_safe`.
pub fn first_unsafe_partial(ps: &Vec<PartialRef>) -> (r: Option<usize>)
    ensures
        r is None <==> partials_safe(pview(ps@)),
        r is Some ==> r->Some_0 < ps@.len(),
{
    let mut k = 0;
    while k < ps.len()
        invariant
            k <= ps@.len(),
            forall|j: int| 0 <= j < k ==> match (#[trigger] pview(ps@)[j]).1 {
                Some(b) => no_unsecure_nodes(b),
                None => true,
            },
        decreases ps@.len() - k,
    {
        if let Some((n, _)) = ps[k].1 {
            if !audit_nodes(n) {
                proof {
                    let v = pview(ps@);
                    assert(match v[k as int].1 {
                        Some(b) => !no_unsecure_nodes(b),
                        None => false,
                    });
                    assert(!partials_safe(v));
                }
                return Some(k);
            }
        }
        k += 1;
    }
    proof {
        let v = pview(ps@);
        assert(forall|j: int| 0 <= j < v.len() ==> match (#[trigger] v[j]).1 {
            Some(b) => no_unsecure_nodes(b),
            None => true,
        });
    }
    None
}

/// Why a checked render did not produce a page.
pub enum Checked<'a> {
    /// The template, or a partial it can reach, has `unsecure` output. The
    /// index is the first partial (of those given) that has some; `None` if
    /// it is the template itself.
    Unsecure(Option<usize>),
    /// The evaluation failed (or the data was refused).
    Failed(Failed<'a>),
}

/// Every special character (`<`, `>`, `"`, `'`) in `out` was written in the
/// template or in a partial.
pub open spec fn specials_from_text(out: Seq<char>, nodes: SNodes, ps: Seq<(Seq<char>, Option<SNodes>)>) -> bool {
    forall|c: char| is_special(c) && out.contains(c)
        ==> nodes_has_char(nodes, c) || partials_have_char(ps, c)
}

/// Render a parsed template only if it, and the partials it can reach, have
/// no `unsecure` output. Then no character of the data reaches the output
/// unescaped: every `<`, `>`, `"` and `'` in it was written in the template
/// or in a partial.
pub fn render_checked<'a>(
    nodes: &'a Nodes,
    anns: &'a Vec<Ann>,
    data: &'a Value<'a>,
    prepared: &Vec<PartialRef<'a>>,
    policy: &Policy,
) -> (r: Result<String, Checked<'a>>)
    requires
        partials_ok(policy_view(*policy), prepared@),
        ann_list_ok(policy_view(*policy), SHtml::Data, view_nodes(*nodes), anns@, 0),
    ensures
        match r {
            Ok(s) => no_unsecure_nodes(view_nodes(*nodes))
                && partials_safe(pview(prepared@))
                && specials_from_text(s@, view_nodes(*nodes), pview(prepared@)),
            Err(Checked::Unsecure(_)) => !(no_unsecure_nodes(view_nodes(*nodes))
                && partials_safe(pview(prepared@))),
            Err(Checked::Failed(_)) => true,
        },
{
    if !audit_nodes(nodes) {
        return Err(Checked::Unsecure(None));
    }
    if let Some(k) = first_unsafe_partial(prepared) {
        return Err(Checked::Unsecure(Some(k)));
    }
    match render_prepared_detailed(nodes, anns, data, prepared, policy) {
        Ok(s) => {
            proof {
                // Rendered: the data was fine, and the string is the evaluation's.
                let env = start_env(root_of(*data), pview(prepared@), policy_view(*policy));
                assert(root_ok(*data));
                let out = eval_nodes(env, SHtml::Data, view_nodes(*nodes));
                assert(out == Ok::<Seq<char>, Error>(s@));
                assert forall|c: char| is_special(c) && s@.contains(c)
                    implies nodes_has_char(view_nodes(*nodes), c) || partials_have_char(pview(prepared@), c) by {
                    xss_nodes(env, SHtml::Data, view_nodes(*nodes), c);
                }
            }
            Ok(s)
        }
        Err(f) => Err(Checked::Failed(f)),
    }
}

} // verus!
