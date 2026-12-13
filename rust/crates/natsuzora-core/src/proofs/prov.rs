//! Where the output comes from (`output_provenance`, `output_provenance_safe`
//! in `formal/Natsuzora/SemanticsProperties.lean`).
//!
//! The output is the pieces put one after the other: text written in the
//! template or in a partial, data that was escaped, and (only if there is
//! `unsecure` output) data that was not. `xss` says what that means for the
//! special characters; this says it in terms of the pieces.

#[cfg(verus_only)]
use crate::audit::*;
#[cfg(verus_only)]
use crate::eval::*;
#[cfg(verus_only)]
use crate::html::*;
#[cfg(verus_only)]
use crate::args::keys_distinct;
#[cfg(verus_only)]
use crate::text::*;
#[cfg(verus_only)]
use crate::types::*;
#[cfg(verus_only)]
use crate::proofs::xss::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// `Seg`: a piece of the output.
pub ghost enum Seg {
    /// Text written in the template or in a partial, as it is.
    Text(Seq<char>),
    /// A string of the data, escaped.
    Esc(Seq<char>),
    /// A string of the data, not escaped (`unsecure`).
    Raw(Seq<char>),
}

/// `Seg.out`: what a piece writes.
pub open spec fn seg_out(s: Seg) -> Seq<char> {
    match s {
        Seg::Text(t) => t,
        Seg::Esc(t) => escape_seq(t),
        Seg::Raw(t) => t,
    }
}

/// `String.join (segs.map Seg.out)`.
pub open spec fn join_segs(segs: Seq<Seg>) -> Seq<char>
    decreases segs.len(),
{
    if segs.len() == 0 { Seq::empty() } else { join_segs(segs.drop_last()) + seg_out(segs[segs.len() - 1]) }
}

pub proof fn lemma_join_segs_append(a: Seq<Seg>, b: Seq<Seg>)
    ensures join_segs(a + b) == join_segs(a) + join_segs(b),
    decreases b.len(),
{
    reveal_with_fuel(join_segs, 2);
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_join_segs_append(a, b.drop_last());
        assert(join_segs(a) + (join_segs(b.drop_last()) + seg_out(b[b.len() - 1]))
            =~= (join_segs(a) + join_segs(b.drop_last())) + seg_out(b[b.len() - 1]));
    }
}

/// `textsNode`: `s` is the text of a text node of `n`, at any depth.
pub open spec fn node_text(n: SNode, s: Seq<char>) -> bool
    decreases n, 2int,
{
    match n {
        SNode::Text(t) => t == s,
        SNode::If(_, t, e) => nodes_text(*t, s) || (match e {
            Some(b) => nodes_text(*b, s),
            None => false,
        }),
        SNode::Unless(_, b) => nodes_text(*b, s),
        SNode::Each(_, _, b) => nodes_text(*b, s),
        _ => false,
    }
}

pub open spec fn nodes_text(ns: SNodes, s: Seq<char>) -> bool
    decreases ns, 0int,
{
    match ns {
        SNodes::Nil => false,
        SNodes::Cons(h, t) => node_text(*h, s) || nodes_text(*t, s),
    }
}

/// `PartialText`: `s` is written in a partial that parses.
pub open spec fn partial_text_of(ps: Seq<(Seq<char>, Option<SNodes>)>, s: Seq<char>) -> bool {
    exists|k: int| 0 <= k < ps.len() && match (#[trigger] ps[k]).1 {
        Some(b) => nodes_text(b, s),
        None => false,
    }
}

/// `SegOk`: the piece is allowed for the nodes `ctx` (and the partials): text
/// is written in them or in a partial; escaped data is always allowed; data
/// that was not escaped only if there is `unsecure` output.
pub open spec fn seg_ok(ps: Seq<(Seq<char>, Option<SNodes>)>, ctx: SNodes, seg: Seg) -> bool {
    match seg {
        Seg::Text(s) => nodes_text(ctx, s) || partial_text_of(ps, s),
        Seg::Esc(_) => true,
        Seg::Raw(_) => !no_unsecure_nodes(ctx) || !partials_safe(ps),
    }
}

/// All the pieces are allowed.
pub open spec fn segs_ok(ps: Seq<(Seq<char>, Option<SNodes>)>, ctx: SNodes, segs: Seq<Seg>) -> bool {
    forall|k: int| 0 <= k < segs.len() ==> seg_ok(ps, ctx, #[trigger] segs[k])
}

/// What is allowed for the nodes of a branch is allowed for the node that has it
/// (`SegOk.mono`), when the branch's texts are the node's and its `unsecure`
/// output is the node's.
pub open spec fn widens(a: SNodes, b: SNodes) -> bool {
    (forall|s: Seq<char>| nodes_text(a, s) ==> nodes_text(b, s))
        && (!no_unsecure_nodes(a) ==> !no_unsecure_nodes(b))
}

pub proof fn lemma_segs_ok_widen(ps: Seq<(Seq<char>, Option<SNodes>)>, a: SNodes, b: SNodes, segs: Seq<Seg>)
    requires widens(a, b), segs_ok(ps, a, segs),
    ensures segs_ok(ps, b, segs),
{
    assert forall|k: int| 0 <= k < segs.len() implies seg_ok(ps, b, #[trigger] segs[k]) by {
        assert(seg_ok(ps, a, segs[k]));
    }
}

/// The nodes `n` alone, as a list.
pub open spec fn single(n: SNode) -> SNodes {
    SNodes::Cons(Box::new(n), Box::new(SNodes::Nil))
}

pub proof fn lemma_single_texts(n: SNode, s: Seq<char>)
    ensures nodes_text(single(n), s) == node_text(n, s),
{
    reveal_with_fuel(nodes_text, 2);
}

pub proof fn lemma_single_safe(n: SNode)
    ensures no_unsecure_nodes(single(n)) == no_unsecure_node(n),
{
    reveal_with_fuel(no_unsecure_nodes, 2);
}

/// A list of nodes: what is allowed for the head's list, and for the tail, is
/// allowed for the whole.
pub proof fn lemma_widens_cons(h: SNode, t: SNodes)
    ensures
        widens(single(h), SNodes::Cons(Box::new(h), Box::new(t))),
        widens(t, SNodes::Cons(Box::new(h), Box::new(t))),
{
    reveal_with_fuel(nodes_text, 2);
    reveal_with_fuel(no_unsecure_nodes, 2);
}

/// The pieces of a list put one after the other are allowed for the list of
/// both (the `segs_ok` of the two halves, widened).
pub proof fn lemma_segs_ok_concat(
    ps: Seq<(Seq<char>, Option<SNodes>)>,
    ctx: SNodes,
    a: Seq<Seg>,
    b: Seq<Seg>,
)
    requires segs_ok(ps, ctx, a), segs_ok(ps, ctx, b),
    ensures segs_ok(ps, ctx, a + b),
{
    assert forall|k: int| 0 <= k < (a + b).len() implies seg_ok(ps, ctx, #[trigger] (a + b)[k]) by {
        if k < a.len() {
            assert((a + b)[k] == a[k]);
        } else {
            assert((a + b)[k] == b[k - a.len()]);
        }
    }
}

/// What a partial writes is written in a partial: pieces allowed for a
/// partial's nodes are allowed for any nodes that include it.
pub proof fn lemma_include_segs_ok(
    ps: Seq<(Seq<char>, Option<SNodes>)>,
    name: Seq<char>,
    body: SNodes,
    ctx: SNodes,
    segs: Seq<Seg>,
)
    requires find_partial(ps, name) == Some(Some(body)), segs_ok(ps, body, segs),
    ensures segs_ok(ps, ctx, segs),
{
    crate::proofs::xss::lemma_find_partial_mem(ps, name, 0);
    let k = choose|k: int| 0 <= k < ps.len() && (#[trigger] ps[k]).1 == Some(body);
    assert forall|j: int| 0 <= j < segs.len() implies seg_ok(ps, ctx, #[trigger] segs[j]) by {
        assert(seg_ok(ps, body, segs[j]));
        match segs[j] {
            Seg::Text(t) => {
                if nodes_text(body, t) {
                    assert(match ps[k].1 { Some(b) => nodes_text(b, t), None => false });
                    assert(partial_text_of(ps, t));
                }
            }
            Seg::Esc(_) => {}
            Seg::Raw(_) => {
                if !no_unsecure_nodes(body) {
                    assert(!partials_safe(ps));
                }
            }
        }
    }
}

pub proof fn lemma_widens_node(n: SNode, branch: SNodes)
    requires
        (n is If && (nodes_branch_of_if(n, branch)))
            || (n is Unless && n->Unless_1 == Box::new(branch))
            || (n is Each && n->Each_2 == Box::new(branch)),
    ensures widens(branch, single(n)),
{
    reveal_with_fuel(nodes_text, 2);
    reveal_with_fuel(no_unsecure_nodes, 2);
    reveal_with_fuel(node_text, 2);
    reveal_with_fuel(no_unsecure_node, 2);
    assert forall|s: Seq<char>| nodes_text(branch, s) implies nodes_text(single(n), s) by {
        lemma_single_texts(n, s);
    }
    lemma_single_safe(n);
}

/// `branch` is the `then` or the `else` of the `if` `n`.
pub open spec fn nodes_branch_of_if(n: SNode, branch: SNodes) -> bool {
    match n {
        SNode::If(_, t, e) => *t == branch || e == Some(Box::new(branch)),
        _ => false,
    }
}

/// The pieces `segs`, allowed for `small`, are allowed for `big` if it widens.
pub proof fn lemma_prov_wrap(
    ps: Seq<(Seq<char>, Option<SNodes>)>,
    small: SNodes,
    big: SNodes,
    segs: Seq<Seg>,
    out: Seq<char>,
)
    requires widens(small, big), join_segs(segs) == out, segs_ok(ps, small, segs),
    ensures exists|s: Seq<Seg>| join_segs(s) == out && segs_ok(ps, big, s),
{
    lemma_segs_ok_widen(ps, small, big, segs);
    assert(join_segs(segs) == out && segs_ok(ps, big, segs));
}

pub proof fn lemma_prov_empty(ps: Seq<(Seq<char>, Option<SNodes>)>, ctx: SNodes)
    ensures exists|s: Seq<Seg>| join_segs(s) == Seq::<char>::empty() && segs_ok(ps, ctx, s),
{
    reveal_with_fuel(join_segs, 2);
    let s = Seq::<Seg>::empty();
    assert(join_segs(s) == Seq::<char>::empty() && segs_ok(ps, ctx, s));
}

pub proof fn lemma_prov_text(ps: Seq<(Seq<char>, Option<SNodes>)>, t: Seq<char>)
    ensures exists|s: Seq<Seg>| join_segs(s) == t && segs_ok(ps, single(SNode::Text(t)), s),
{
    let segs = seq![Seg::Text(t)];
    reveal_with_fuel(join_segs, 2);
    assert(segs.drop_last() =~= Seq::<Seg>::empty());
    lemma_single_texts(SNode::Text(t), t);
    assert(join_segs(segs) == t);
    assert(segs_ok(ps, single(SNode::Text(t)), segs));
}

pub proof fn lemma_prov_esc(ps: Seq<(Seq<char>, Option<SNodes>)>, ctx: SNodes, t: Seq<char>)
    ensures exists|s: Seq<Seg>| join_segs(s) == escape_seq(t) && segs_ok(ps, ctx, s),
{
    let segs = seq![Seg::Esc(t)];
    reveal_with_fuel(join_segs, 2);
    assert(segs.drop_last() =~= Seq::<Seg>::empty());
    assert(Seq::<char>::empty() + escape_seq(t) =~= escape_seq(t));
    assert(join_segs(segs) == escape_seq(t) && segs_ok(ps, ctx, segs));
}

pub proof fn lemma_prov_raw(ps: Seq<(Seq<char>, Option<SNodes>)>, p: Seq<Seq<char>>, t: Seq<char>)
    ensures
        exists|s: Seq<Seg>| join_segs(s) == t && segs_ok(ps, single(SNode::Unsecure(p)), s),
{
    let n = SNode::Unsecure(p);
    let segs = seq![Seg::Raw(t)];
    reveal_with_fuel(join_segs, 2);
    assert(segs.drop_last() =~= Seq::<Seg>::empty());
    assert(Seq::<char>::empty() + t =~= t);
    lemma_single_safe(n);
    assert(join_segs(segs) == t && segs_ok(ps, single(n), segs));
}

/// `output_provenance` for one node.
pub proof fn prov_node(env: Env, st: SHtml, n: SNode)
    requires eval_node(env, st, n) is Ok,
    ensures
        exists|segs: Seq<Seg>| join_segs(segs) == eval_node(env, st, n)->Ok_0
            && segs_ok(env.partials, single(n), segs),
    decreases remaining(env.partials, env.stack), n, 2int,
{
    reveal_with_fuel(eval_node, 2);
    let ps = env.partials;
    match n {
        SNode::Text(t) => lemma_prov_text(ps, t),
        SNode::Var(p, m) => {
            if let Ok(v) = resolve(env, p) {
                if let Ok(s) = stringify(m, v) {
                    lemma_prov_esc(ps, single(n), s);
                }
            }
        }
        SNode::Unsecure(p) => {
            if let Ok(v) = resolve(env, p) {
                if let Ok(s) = plain(v) {
                    lemma_prov_raw(ps, p, s);
                }
            }
        }
        SNode::If(p, t, e) => {
            if let Ok(v) = resolve(env, p) {
                if truthy(v) {
                    prov_nodes(env, st, *t);
                    let segs = choose|segs: Seq<Seg>| join_segs(segs) == eval_nodes(env, st, *t)->Ok_0
                        && segs_ok(ps, *t, segs);
                    lemma_widens_node(n, *t);
                    lemma_prov_wrap(ps, *t, single(n), segs, eval_nodes(env, st, *t)->Ok_0);
                } else {
                    match e {
                        Some(b) => {
                            prov_nodes(env, st, *b);
                            let segs = choose|segs: Seq<Seg>| join_segs(segs) == eval_nodes(env, st, *b)->Ok_0
                                && segs_ok(ps, *b, segs);
                            lemma_widens_node(n, *b);
                            lemma_prov_wrap(ps, *b, single(n), segs, eval_nodes(env, st, *b)->Ok_0);
                        }
                        None => lemma_prov_empty(ps, single(n)),
                    }
                }
            }
        }
        SNode::Unless(p, b) => {
            if let Ok(v) = resolve(env, p) {
                if truthy(v) {
                    lemma_prov_empty(ps, single(n));
                } else {
                    prov_nodes(env, st, *b);
                    let segs = choose|segs: Seq<Seg>| join_segs(segs) == eval_nodes(env, st, *b)->Ok_0
                        && segs_ok(ps, *b, segs);
                    lemma_widens_node(n, *b);
                    lemma_prov_wrap(ps, *b, single(n), segs, eval_nodes(env, st, *b)->Ok_0);
                }
            }
        }
        SNode::Each(p, name, b) => {
            if let Ok(v) = resolve(env, p) {
                if let Value::Arr(xs) = v {
                    let none = Seq::<Seg>::empty();
                    reveal_with_fuel(join_segs, 2);
                    assert(segs_ok(ps, *b, none));
                    prov_each(env, each_entry(env.policy, st, *b), name, *b, xs@, 0, Seq::empty(), none);
                    let out = eval_each(env, each_entry(env.policy, st, *b), name, *b, xs@, 0, Seq::empty())->Ok_0;
                    let segs = choose|segs: Seq<Seg>| join_segs(segs) == out && segs_ok(ps, *b, segs);
                    lemma_widens_node(n, *b);
                    lemma_prov_wrap(ps, *b, single(n), segs, out);
                }
            }
        }
        SNode::Include(name, args) => {
            if keys_distinct(args) && !env.stack.contains(name) {
                if let Some(Some(body)) = find_partial(env.partials, name) {
                    if partial_ok(env.policy, body) && eval_args(env, args, 0) is Ok {
                        let bound = eval_args(env, args, 0)->Ok_0;
                        let inner = Env {
                            scopes: env.scopes + bound,
                            stack: env.stack.push(name),
                            ..env
                        };
                        lemma_find_partial_name(env.partials, name, 0);
                        lemma_remaining_lt(env.partials, env.stack, name, 0);
                        prov_nodes(inner, SHtml::Data, body);
                        let out = eval_nodes(inner, SHtml::Data, body)->Ok_0;
                        let segs = choose|segs: Seq<Seg>| join_segs(segs) == out && segs_ok(ps, body, segs);
                        lemma_include_segs_ok(ps, name, body, single(n), segs);
                        assert(join_segs(segs) == out && segs_ok(ps, single(n), segs));
                    }
                }
            }
        }
    }
}

/// `output_provenance` for a list of nodes.
pub proof fn prov_nodes(env: Env, st: SHtml, ns: SNodes)
    requires eval_nodes(env, st, ns) is Ok,
    ensures
        exists|segs: Seq<Seg>| join_segs(segs) == eval_nodes(env, st, ns)->Ok_0
            && segs_ok(env.partials, ns, segs),
    decreases remaining(env.partials, env.stack), ns, 0int,
{
    reveal_with_fuel(eval_nodes, 2);
    let ps = env.partials;
    match ns {
        SNodes::Nil => lemma_prov_empty(ps, ns),
        SNodes::Cons(h, t) => {
            if let Ok(a) = eval_node(env, st, *h) {
                if let Ok(b) = eval_nodes(env, after_node(env.policy, st, *h), *t) {
                    prov_node(env, st, *h);
                    prov_nodes(env, after_node(env.policy, st, *h), *t);
                    let s1 = choose|segs: Seq<Seg>| join_segs(segs) == a && segs_ok(ps, single(*h), segs);
                    let s2 = choose|segs: Seq<Seg>| join_segs(segs) == b && segs_ok(ps, *t, segs);
                    lemma_widens_cons(*h, *t);
                    lemma_segs_ok_widen(ps, single(*h), ns, s1);
                    lemma_segs_ok_widen(ps, *t, ns, s2);
                    lemma_segs_ok_concat(ps, ns, s1, s2);
                    lemma_join_segs_append(s1, s2);
                    assert(eval_nodes(env, st, ns)->Ok_0 == a + b);
                    assert(join_segs(s1 + s2) == a + b && segs_ok(ps, ns, s1 + s2));
                }
            }
        }
    }
}

/// `output_provenance` for the iterations of an `each`, with the pieces of the
/// earlier ones in `segs0`.
pub proof fn prov_each(
    env: Env,
    st: SHtml,
    name: Seq<char>,
    body: SNodes,
    items: Seq<Value>,
    i: int,
    acc: Seq<char>,
    segs0: Seq<Seg>,
)
    requires
        eval_each(env, st, name, body, items, i, acc) is Ok,
        join_segs(segs0) == acc,
        segs_ok(env.partials, body, segs0),
    ensures
        exists|segs: Seq<Seg>| join_segs(segs) == eval_each(env, st, name, body, items, i, acc)->Ok_0
            && segs_ok(env.partials, body, segs),
    decreases remaining(env.partials, env.stack), body, items.len() - i,
{
    reveal_with_fuel(eval_each, 2);
    let ps = env.partials;
    if 0 <= i < items.len() && !binds(env, name) {
        let inner = Env { scopes: env.scopes.push((name, items[i])), ..env };
        if let Ok(a) = eval_nodes(inner, st, body) {
            prov_nodes(inner, st, body);
            let sa = choose|segs: Seq<Seg>| join_segs(segs) == a && segs_ok(ps, body, segs);
            lemma_join_segs_append(segs0, sa);
            lemma_segs_ok_concat(ps, body, segs0, sa);
            prov_each(env, st, name, body, items, i + 1, acc + a, segs0 + sa);
        }
    }
}

/// `output_provenance` for the iterations of an `each`, from the first: the
/// judgment `Judge.each name body items` of the Lean development.
pub proof fn prov_each_all(env: Env, st: SHtml, name: Seq<char>, body: SNodes, items: Seq<Value>)
    requires eval_each(env, st, name, body, items, 0, Seq::empty()) is Ok,
    ensures
        exists|segs: Seq<Seg>| join_segs(segs) == eval_each(env, st, name, body, items, 0, Seq::empty())->Ok_0
            && segs_ok(env.partials, body, segs),
{
    reveal_with_fuel(join_segs, 2);
    let none = Seq::<Seg>::empty();
    assert(segs_ok(env.partials, body, none));
    prov_each(env, st, name, body, items, 0, Seq::empty(), none);
}

/// The pieces are text allowed for `ctx` and the partials, or escaped data:
/// none is data that was not escaped (`output_provenance_safe`).
pub open spec fn segs_safe(ps: Seq<(Seq<char>, Option<SNodes>)>, ctx: SNodes, segs: Seq<Seg>) -> bool {
    forall|k: int| 0 <= k < segs.len() ==> (#[trigger] segs[k] is Text
        && (nodes_text(ctx, segs[k]->Text_0) || partial_text_of(ps, segs[k]->Text_0)))
        || segs[k] is Esc
}

/// With no `unsecure` output in `ctx` or the partials, the pieces allowed for
/// them are of that kind.
pub proof fn lemma_segs_ok_safe(ps: Seq<(Seq<char>, Option<SNodes>)>, ctx: SNodes, segs: Seq<Seg>)
    requires segs_ok(ps, ctx, segs), no_unsecure_nodes(ctx), partials_safe(ps),
    ensures segs_safe(ps, ctx, segs),
{
    assert forall|k: int| 0 <= k < segs.len() implies (#[trigger] segs[k] is Text
        && (nodes_text(ctx, segs[k]->Text_0) || partial_text_of(ps, segs[k]->Text_0)))
        || segs[k] is Esc by {
        assert(seg_ok(ps, ctx, segs[k]));
    }
}

/// `output_provenance_safe` for a list of nodes: with no `unsecure` output in
/// the nodes or the partials, the output is text and escaped data only.
pub proof fn prov_nodes_safe(env: Env, st: SHtml, ns: SNodes)
    requires
        eval_nodes(env, st, ns) is Ok,
        no_unsecure_nodes(ns),
        partials_safe(env.partials),
    ensures
        exists|segs: Seq<Seg>| join_segs(segs) == eval_nodes(env, st, ns)->Ok_0
            && segs_safe(env.partials, ns, segs),
{
    prov_nodes(env, st, ns);
    let segs = choose|segs: Seq<Seg>| join_segs(segs) == eval_nodes(env, st, ns)->Ok_0
        && segs_ok(env.partials, ns, segs);
    lemma_segs_ok_safe(env.partials, ns, segs);
}

/// `output_provenance_safe` for one node.
pub proof fn prov_node_safe(env: Env, st: SHtml, n: SNode)
    requires
        eval_node(env, st, n) is Ok,
        no_unsecure_node(n),
        partials_safe(env.partials),
    ensures
        exists|segs: Seq<Seg>| join_segs(segs) == eval_node(env, st, n)->Ok_0
            && segs_safe(env.partials, single(n), segs),
{
    prov_node(env, st, n);
    let segs = choose|segs: Seq<Seg>| join_segs(segs) == eval_node(env, st, n)->Ok_0
        && segs_ok(env.partials, single(n), segs);
    lemma_single_safe(n);
    lemma_segs_ok_safe(env.partials, single(n), segs);
}

/// `output_provenance_safe` for the iterations of an `each`.
pub proof fn prov_each_safe(env: Env, st: SHtml, name: Seq<char>, body: SNodes, items: Seq<Value>)
    requires
        eval_each(env, st, name, body, items, 0, Seq::empty()) is Ok,
        no_unsecure_nodes(body),
        partials_safe(env.partials),
    ensures
        exists|segs: Seq<Seg>| join_segs(segs) == eval_each(env, st, name, body, items, 0, Seq::empty())->Ok_0
            && segs_safe(env.partials, body, segs),
{
    prov_each_all(env, st, name, body, items);
    let segs = choose|segs: Seq<Seg>| join_segs(segs) == eval_each(env, st, name, body, items, 0, Seq::empty())->Ok_0
        && segs_ok(env.partials, body, segs);
    lemma_segs_ok_safe(env.partials, body, segs);
}

} // verus!
