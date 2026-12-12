//! The escape-safety theorem (Lean `xss_safe`, `SemanticsProperties.lean`),
//! proved for the evaluation specification of `eval.rs`.
//!
//! If a template and the partials have no `unsecure` node, every special
//! character (`<`, `>`, `"`, `'`) that appears in its output is written
//! in the template text or in a partial's text. A character from the data cannot reach the output
//! unescaped. (`&` is not special here: the escaped forms contain it.)

#[cfg(verus_only)]
use crate::eval::*;
#[cfg(verus_only)]
use crate::parse::parse_source;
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

/// `PartialsSafe`: no partial that reads has an `unsecure` node.
pub open spec fn partials_safe(ps: Seq<(Seq<char>, Seq<char>)>) -> bool {
    forall|k: int| 0 <= k < ps.len() ==> match parse_source(#[trigger] ps[k].1) {
        Ok(b) => no_unsecure_nodes(b),
        Err(_) => true,
    }
}

/// `PartialChars`: `c` is in the text of some partial that reads.
pub open spec fn partials_have_char(ps: Seq<(Seq<char>, Seq<char>)>, c: char) -> bool {
    exists|k: int| 0 <= k < ps.len() && match parse_source(#[trigger] ps[k].1) {
        Ok(b) => nodes_has_char(b, c),
        Err(_) => false,
    }
}

/// A partial found by name is one of the list.
pub proof fn lemma_find_partial_mem(ps: Seq<(Seq<char>, Seq<char>)>, name: Seq<char>, i: int)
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

pub proof fn xss_node(env: Env, n: SNode, c: char)
    requires
        is_special(c),
        partials_safe(env.partials),
        no_unsecure_node(n),
        eval_node(env, n) is Ok,
        eval_node(env, n)->Ok_0.contains(c),
    ensures node_has_char(n, c) || partials_have_char(env.partials, c),
    decreases env.partials.len() - env.stack.len(), n, 2int,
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
                    xss_nodes(env, *t, c);
                } else if let Some(b) = e {
                    xss_nodes(env, *b, c);
                }
            }
        }
        SNode::Unless(p, b) => {
            if let Ok(v) = resolve(env, p) {
                if !truthy(v) {
                    xss_nodes(env, *b, c);
                }
            }
        }
        SNode::Each(p, name, b) => {
            if let Ok(v) = resolve(env, p) {
                if let Value::Arr(xs) = v {
                    xss_each(env, name, *b, xs@, 0, Seq::empty(), c);
                }
            }
        }
        SNode::Include(name, args) => {
            if !env.stack.contains(name) {
                if let Some(src) = find_partial(env.partials, name) {
                    if let Ok(body) = parse_source(src) {
                        if let Ok(bound) = eval_args(env, args, 0) {
                            if env.stack.len() < env.partials.len() {
                                let inner = Env {
                                    scopes: env.scopes + bound,
                                    stack: env.stack.push(name),
                                    ..env
                                };
                                lemma_find_partial_mem(env.partials, name, 0);
                                let k = choose|k: int| 0 <= k < env.partials.len()
                                    && (#[trigger] env.partials[k]).1 == src;
                                assert(no_unsecure_nodes(body));
                                xss_nodes(inner, body, c);
                                if nodes_has_char(body, c) {
                                    assert(env.partials[k].1 == src);
                                    assert(partials_have_char(env.partials, c));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

pub proof fn xss_nodes(env: Env, ns: SNodes, c: char)
    requires
        is_special(c),
        partials_safe(env.partials),
        no_unsecure_nodes(ns),
        eval_nodes(env, ns) is Ok,
        eval_nodes(env, ns)->Ok_0.contains(c),
    ensures nodes_has_char(ns, c) || partials_have_char(env.partials, c),
    decreases env.partials.len() - env.stack.len(), ns, 0int,
{
    if let SNodes::Cons(h, t) = ns {
        if let Ok(a) = eval_node(env, *h) {
            if let Ok(b) = eval_nodes(env, *t) {
                lemma_contains_add(a, b, c);
                if a.contains(c) {
                    xss_node(env, *h, c);
                } else {
                    xss_nodes(env, *t, c);
                }
            }
        }
    }
}

/// The iterations from item `i`, with `acc` written so far.
pub proof fn xss_each(
    env: Env,
    name: Seq<char>,
    body: SNodes,
    items: Seq<Value>,
    i: int,
    acc: Seq<char>,
    c: char,
)
    requires
        is_special(c),
        partials_safe(env.partials),
        no_unsecure_nodes(body),
        eval_each(env, name, body, items, i, acc) is Ok,
        eval_each(env, name, body, items, i, acc)->Ok_0.contains(c),
    ensures acc.contains(c) || nodes_has_char(body, c) || partials_have_char(env.partials, c),
    decreases env.partials.len() - env.stack.len(), body, items.len() - i,
{
    if 0 <= i < items.len() && !binds(env, name) {
        let inner = Env { scopes: env.scopes.push((name, items[i])), ..env };
        if let Ok(a) = eval_nodes(inner, body) {
            lemma_contains_add(acc, a, c);
            xss_each(env, name, body, items, i + 1, acc + a, c);
            if (acc + a).contains(c) && !acc.contains(c) {
                xss_nodes(inner, body, c);
            }
        }
    }
}

} // verus!
