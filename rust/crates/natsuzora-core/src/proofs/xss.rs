//! The escape-safety theorem (Lean `xss_safe`, `SemanticsProperties.lean`),
//! proved for the evaluation specification of `eval/spec.rs`.
//!
//! If a template and the partials have no `unsecure` node, every special
//! character (`<`, `>`, `"`, `'`) that appears in its output is written
//! in the template text or in a partial's text. A character from the data cannot reach the output
//! unescaped. (`&` is not special here: the escaped forms contain it.)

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
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

pub open spec fn is_special(c: char) -> bool {
    c == '<' || c == '>' || c == '"' || c == '\''
}

/// `NoUnsecureNode` / `NoUnsecureNodes`.
pub open spec fn no_unsecure_node(n: SNode) -> bool
    decreases n, 2int,
{
    match n {
        SNode::Unsecure(_) => false,
        SNode::If(_, t, e) => no_unsecure_nodes(*t) && (match e {
            Some(b) => no_unsecure_nodes(*b),
            None => true,
        }),
        SNode::Unless(_, b) => no_unsecure_nodes(*b),
        SNode::Each(_, _, b) => no_unsecure_nodes(*b),
        _ => true,
    }
}

pub open spec fn no_unsecure_nodes(ns: SNodes) -> bool
    decreases ns, 0int,
{
    match ns {
        SNodes::Nil => true,
        SNodes::Cons(h, t) => no_unsecure_node(*h) && no_unsecure_nodes(*t),
    }
}

/// `c` appears in some text node of the template.
pub open spec fn node_has_char(n: SNode, c: char) -> bool
    decreases n, 2int,
{
    match n {
        SNode::Text(s) => s.contains(c),
        SNode::If(_, t, e) => nodes_has_char(*t, c) || (match e {
            Some(b) => nodes_has_char(*b, c),
            None => false,
        }),
        SNode::Unless(_, b) => nodes_has_char(*b, c),
        SNode::Each(_, _, b) => nodes_has_char(*b, c),
        _ => false,
    }
}

pub open spec fn nodes_has_char(ns: SNodes, c: char) -> bool
    decreases ns, 0int,
{
    match ns {
        SNodes::Nil => false,
        SNodes::Cons(h, t) => node_has_char(*h, c) || nodes_has_char(*t, c),
    }
}

/// `PartialsSafe`: no partial that parses has an `unsecure` node.
pub open spec fn partials_safe(ps: Seq<(Seq<char>, Option<SNodes>)>) -> bool {
    forall|k: int| 0 <= k < ps.len() ==> match (#[trigger] ps[k]).1 {
        Some(b) => no_unsecure_nodes(b),
        None => true,
    }
}

/// `PartialChars`: `c` is in the text of some partial that parses.
pub open spec fn partials_have_char(ps: Seq<(Seq<char>, Option<SNodes>)>, c: char) -> bool {
    exists|k: int| 0 <= k < ps.len() && match (#[trigger] ps[k]).1 {
        Some(b) => nodes_has_char(b, c),
        None => false,
    }
}

/// A partial found by name is one of the list.
pub proof fn lemma_find_partial_mem(ps: Seq<(Seq<char>, Option<SNodes>)>, name: Seq<char>, i: int)
    requires find_partial_from(ps, name, i) is Some,
    ensures exists|k: int| 0 <= k < ps.len() && (#[trigger] ps[k]).1 == find_partial_from(ps, name, i)->Some_0,
    decreases ps.len() - i,
{
    if 0 <= i < ps.len() && ps[i].0 != name {
        lemma_find_partial_mem(ps, name, i + 1);
    }
}

/// Escaping removes every special character (`escape_no_special`).
pub proof fn escape_no_special(s: Seq<char>, c: char)
    requires is_special(c),
    ensures !escape_seq(s).contains(c),
    decreases s.len(),
{
    reveal_with_fuel(escape_seq, 2);
    if s.len() > 0 {
        let tail = s.subrange(1, s.len() as int);
        escape_no_special(tail, c);
        let head = escape_char_seq(s[0]);
        assert(!head.contains(c));
        lemma_contains_add(head, escape_seq(tail), c);
    }
}

pub proof fn lemma_contains_add(a: Seq<char>, b: Seq<char>, c: char)
    ensures (a + b).contains(c) <==> (a.contains(c) || b.contains(c)),
{
    if (a + b).contains(c) {
        let i = choose|i: int| 0 <= i < (a + b).len() && (a + b)[i] == c;
        if i < a.len() {
            assert(a[i] == c);
        } else {
            assert(b[i - a.len()] == c);
        }
    }
    if a.contains(c) {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == c;
        assert((a + b)[i] == c);
    }
    if b.contains(c) {
        let i = choose|i: int| 0 <= i < b.len() && b[i] == c;
        assert((a + b)[a.len() + i] == c);
    }
}

pub proof fn xss_node(env: Env, st: SHtml, n: SNode, c: char)
    requires
        is_special(c),
        partials_safe(env.partials),
        no_unsecure_node(n),
        eval_node(env, st, n) is Ok,
        eval_node(env, st, n)->Ok_0.contains(c),
    ensures node_has_char(n, c) || partials_have_char(env.partials, c),
    decreases remaining(env.partials, env.stack), n, 2int,
{
    match n {
        SNode::Text(_) => {}
        SNode::Var(p, m) => {
            if let Ok(v) = resolve(env, p) {
                if let Ok(s) = stringify(m, v) {
                    escape_no_special(s, c);
                }
            }
        }
        SNode::Unsecure(_) => {}
        SNode::If(p, t, e) => {
            if let Ok(v) = resolve(env, p) {
                if truthy(v) {
                    xss_nodes(env, st, *t, c);
                } else if let Some(b) = e {
                    xss_nodes(env, st, *b, c);
                }
            }
        }
        SNode::Unless(p, b) => {
            if let Ok(v) = resolve(env, p) {
                if !truthy(v) {
                    xss_nodes(env, st, *b, c);
                }
            }
        }
        SNode::Each(p, name, b) => {
            if let Ok(v) = resolve(env, p) {
                if let Value::Arr(xs) = v {
                    xss_each(env, each_entry(env.policy, st, *b), name, *b, xs@, 0, Seq::empty(), c);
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
                        lemma_find_partial_mem(env.partials, name, 0);
                        lemma_find_partial_name(env.partials, name, 0);
                        lemma_remaining_lt(env.partials, env.stack, name, 0);
                        let k = choose|k: int| 0 <= k < env.partials.len()
                            && (#[trigger] env.partials[k]).1 == Some(body);
                        assert(no_unsecure_nodes(body));
                        xss_nodes(inner, SHtml::Data, body, c);
                        if nodes_has_char(body, c) {
                            assert(partials_have_char(env.partials, c));
                        }
                    }
                }
            }
        }
    }
}

pub proof fn xss_nodes(env: Env, st: SHtml, ns: SNodes, c: char)
    requires
        is_special(c),
        partials_safe(env.partials),
        no_unsecure_nodes(ns),
        eval_nodes(env, st, ns) is Ok,
        eval_nodes(env, st, ns)->Ok_0.contains(c),
    ensures nodes_has_char(ns, c) || partials_have_char(env.partials, c),
    decreases remaining(env.partials, env.stack), ns, 0int,
{
    if let SNodes::Cons(h, t) = ns {
        if let Ok(a) = eval_node(env, st, *h) {
            if let Ok(b) = eval_nodes(env, after_node(env.policy, st, *h), *t) {
                lemma_contains_add(a, b, c);
                if a.contains(c) {
                    xss_node(env, st, *h, c);
                } else {
                    xss_nodes(env, after_node(env.policy, st, *h), *t, c);
                }
            }
        }
    }
}

/// The iterations from item `i`, with `acc` written so far.
pub proof fn xss_each<'a>(
    env: Env,
    st: SHtml,
    name: Seq<char>,
    body: SNodes,
    items: Seq<Value<'a>>,
    i: int,
    acc: Seq<char>,
    c: char,
)
    requires
        is_special(c),
        partials_safe(env.partials),
        no_unsecure_nodes(body),
        eval_each(env, st, name, body, items, i, acc) is Ok,
        eval_each(env, st, name, body, items, i, acc)->Ok_0.contains(c),
    ensures acc.contains(c) || nodes_has_char(body, c) || partials_have_char(env.partials, c),
    decreases remaining(env.partials, env.stack), body, items.len() - i,
{
    if 0 <= i < items.len() && !binds(env, name) {
        let inner = Env { scopes: env.scopes.push((name, items[i])), ..env };
        if let Ok(a) = eval_nodes(inner, st, body) {
            lemma_contains_add(acc, a, c);
            xss_each(env, st, name, body, items, i + 1, acc + a, c);
            if (acc + a).contains(c) && !acc.contains(c) {
                xss_nodes(inner, st, body, c);
            }
        }
    }
}

} // verus!
