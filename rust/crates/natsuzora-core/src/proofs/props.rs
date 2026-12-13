//! Properties of the evaluation specification that the Lean development proves
//! of its reference (`formal/Natsuzora/SemanticsProperties.lean`), proved here
//! of the specification the executable code is proved equal to.
//!
//! None of these is about the code directly; they are what the specification
//! says about itself, so that a change to it that broke one would be found.

#[cfg(verus_only)]
use crate::partials::pparse_seq;
#[cfg(verus_only)]
use crate::data::*;
#[cfg(verus_only)]
use crate::eval::*;
#[cfg(verus_only)]
use crate::html::*;
#[cfg(verus_only)]
use crate::lex::*;
#[cfg(verus_only)]
use crate::parse::parse_source;
#[cfg(verus_only)]
use crate::args::keys_distinct;
#[cfg(verus_only)]
use crate::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

// ------------------------------------------------------------ order (spec 6)

/// `eval_first_error`: if the first node fails, that is the result, whatever
/// the nodes after it are.
pub proof fn eval_first_error(env: Env, st: SHtml, n: SNode, ns: SNodes, e: Error)
    requires eval_node(env, st, n) == Err::<Seq<char>, Error>(e),
    ensures eval_nodes(env, st, SNodes::Cons(Box::new(n), Box::new(ns))) == Err::<Seq<char>, Error>(e),
{
    reveal_with_fuel(eval_nodes, 2);
}

/// `evalNodes_cons_inv`: the evaluation of a list splits at its first node:
/// the first node's error, or its output followed by the rest's result. The
/// rest is evaluated in the same environment, so what the first node binds
/// (an `each` variable, the arguments of an `include`) is not seen by it, and
/// in the context the analysis leaves after the first node.
pub proof fn eval_nodes_cons(env: Env, st: SHtml, n: SNode, ns: SNodes)
    ensures
        eval_nodes(env, st, SNodes::Cons(Box::new(n), Box::new(ns))) == match eval_node(env, st, n) {
            Err(e) => Err::<Seq<char>, Error>(e),
            Ok(a) => match eval_nodes(env, after_node(env.policy, st, n), ns) {
                Err(e) => Err::<Seq<char>, Error>(e),
                Ok(b) => Ok(a + b),
            },
        },
{
    reveal_with_fuel(eval_nodes, 2);
}

/// Joining two lists of nodes.
pub open spec fn snodes_append(a: SNodes, b: SNodes) -> SNodes
    decreases a,
{
    match a {
        SNodes::Nil => b,
        SNodes::Cons(h, t) => SNodes::Cons(h, Box::new(snodes_append(*t, b))),
    }
}

/// `afterNodes`: the context the evaluation goes on in after a list of nodes.
pub open spec fn after_nodes(p: SPolicy, st: SHtml, ns: SNodes) -> SHtml
    decreases ns,
{
    match ns {
        SNodes::Nil => st,
        SNodes::Cons(h, t) => after_nodes(p, after_node(p, st, *h), *t),
    }
}

/// `evalNodes_append`: the evaluation of two lists in a row is the first's,
/// then the second's, in the context the analysis leaves after the first; if
/// the first fails the second is not evaluated.
pub proof fn eval_nodes_append(env: Env, st: SHtml, a: SNodes, b: SNodes)
    ensures
        eval_nodes(env, st, snodes_append(a, b)) == match eval_nodes(env, st, a) {
            Err(e) => Err::<Seq<char>, Error>(e),
            Ok(x) => match eval_nodes(env, after_nodes(env.policy, st, a), b) {
                Err(e) => Err::<Seq<char>, Error>(e),
                Ok(y) => Ok(x + y),
            },
        },
    decreases a,
{
    reveal_with_fuel(eval_nodes, 2);
    reveal_with_fuel(snodes_append, 2);
    match a {
        SNodes::Nil => {
            if let Ok(y) = eval_nodes(env, st, b) {
                assert(Seq::<char>::empty() + y =~= y);
            }
        }
        SNodes::Cons(h, t) => {
            if let Ok(x1) = eval_node(env, st, *h) {
                let s1 = after_node(env.policy, st, *h);
                eval_nodes_append(env, s1, *t, b);
                if let Ok(x2) = eval_nodes(env, s1, *t) {
                    if let Ok(y) = eval_nodes(env, after_nodes(env.policy, s1, *t), b) {
                        assert(x1 + (x2 + y) =~= (x1 + x2) + y);
                    }
                }
            }
        }
    }
}

// ------------------------------------------------- `if` and `unless` (4.5.1)

/// `if_unless_dual`: for the same value, `if` (with no `else`) and `unless`
/// swap the body's result and the empty output.
pub proof fn if_unless_dual(env: Env, st: SHtml, p: Seq<Seq<char>>, v: Value, body: SNodes)
    requires resolve(env, p) == Ok::<Value, Error>(v),
    ensures
        truthy(v) ==> eval_node(env, st, SNode::If(p, Box::new(body), None)) == eval_nodes(env, st, body)
            && eval_node(env, st, SNode::Unless(p, Box::new(body))) == Ok::<Seq<char>, Error>(Seq::empty()),
        !truthy(v) ==> eval_node(env, st, SNode::If(p, Box::new(body), None))
                == Ok::<Seq<char>, Error>(Seq::empty())
            && eval_node(env, st, SNode::Unless(p, Box::new(body))) == eval_nodes(env, st, body),
{
    reveal_with_fuel(eval_node, 2);
}

// ------------------------------------------------------- `each` (4.5.2)

/// `each_first_error`: the iterations go from left to right and stop at the
/// first error: if the first fails (and the name is free), the others are not
/// evaluated.
pub proof fn each_first_error(
    env: Env,
    st: SHtml,
    name: Seq<char>,
    body: SNodes,
    items: Seq<Value>,
    i: int,
    acc: Seq<char>,
    e: Error,
)
    requires
        0 <= i < items.len(),
        !binds(env, name),
        eval_nodes(Env { scopes: env.scopes.push((name, items[i])), ..env }, st, body)
            == Err::<Seq<char>, Error>(e),
    ensures eval_each(env, st, name, body, items, i, acc) == Err::<Seq<char>, Error>(e),
{
    reveal_with_fuel(eval_each, 2);
}

// ---------------------------------------------------- scopes (spec 5, 4.6.2)

/// The last index of `s` at or before `j` whose name is `k`, found by
/// `find_last`, is what the lookup gives: an argument of `include` is in a
/// scope of its own, after (inside) the caller's.
/// Adding scopes after `s` does not change what is found in `s` itself.
pub proof fn lemma_find_last_prefix(s: Seq<(Seq<char>, Value)>, b: Seq<(Seq<char>, Value)>, k: Seq<char>, i: int)
    requires i < s.len(),
    ensures find_last(s + b, k, i) == find_last(s, k, i),
    decreases i + 1,
{
    if i >= 0 {
        assert((s + b)[i] == s[i]);
        lemma_find_last_prefix(s, b, k, i - 1);
    }
}

pub proof fn lemma_find_last_no_key(s: Seq<(Seq<char>, Value)>, b: Seq<(Seq<char>, Value)>, k: Seq<char>, j: int)
    requires
        -1 <= j < b.len(),
        forall|m: int| 0 <= m <= j ==> (#[trigger] b[m]).0 != k,
    ensures find_last(s + b, k, s.len() + j) == find_last(s, k, s.len() - 1),
    decreases j + 1,
{
    if j >= 0 {
        assert((s + b)[s.len() + j] == b[j]);
        lemma_find_last_no_key(s, b, k, j - 1);
    } else {
        lemma_find_last_prefix(s, b, k, s.len() - 1);
    }
}

pub proof fn lemma_find_last_arg(
    s: Seq<(Seq<char>, Value)>,
    b: Seq<(Seq<char>, Value)>,
    k: Seq<char>,
    i: int,
    j: int,
)
    requires
        0 <= i <= j < b.len(),
        b[i].0 == k,
        forall|x: int, y: int| 0 <= x < y < b.len() ==> (#[trigger] b[x]).0 != (#[trigger] b[y]).0,
    ensures find_last(s + b, k, s.len() + j) == Some(b[i].1),
    decreases j - i,
{
    assert((s + b)[s.len() + j] == b[j]);
    if j > i {
        assert(b[j].0 != b[i].0);
        lemma_find_last_arg(s, b, k, i, j - 1);
    }
}

/// The arguments of an `include` are one scope, and a name is bound once in a
/// scope: an `include` that binds one twice is a syntax error, before anything
/// is looked up (the parser refuses it as well, so this is only for a tree that
/// was not built by the parser).
pub proof fn include_duplicate_args_error(env: Env, st: SHtml, name: Seq<char>, args: Seq<(Seq<char>, Seq<Seq<char>>)>)
    requires !keys_distinct(args),
    ensures eval_node(env, st, SNode::Include(name, args)) == Err::<Seq<char>, Error>(Error::Parse),
{
    reveal_with_fuel(eval_node, 2);
}

/// `include_arg_wins`: an argument of an `include` hides a variable of the
/// same name (spec 5.2, 4.6.2). The names of the arguments are distinct (an
/// `include` that repeats one is refused, `include_duplicate_args_error`).
pub proof fn include_arg_wins(env: Env, bound: Seq<(Seq<char>, Value)>, k: Seq<char>, i: int)
    requires
        0 <= i < bound.len(),
        bound[i].0 == k,
        forall|x: int, y: int| 0 <= x < y < bound.len() ==> (#[trigger] bound[x]).0 != (#[trigger] bound[y]).0,
    ensures
        lookup(Env { scopes: env.scopes + bound, ..env }, k) == Some(bound[i].1),
{
    lemma_find_last_arg(env.scopes, bound, k, i, bound.len() - 1);
    assert((env.scopes + bound).len() - 1 == env.scopes.len() + bound.len() - 1);
}

/// `include_caller_visible`: a name that is not an argument is resolved as in
/// the caller's environment (the caller's variables can be read from the
/// partial, spec 4.6.2).
pub proof fn include_caller_visible(env: Env, bound: Seq<(Seq<char>, Value)>, k: Seq<char>)
    requires forall|m: int| 0 <= m < bound.len() ==> (#[trigger] bound[m]).0 != k,
    ensures lookup(Env { scopes: env.scopes + bound, ..env }, k) == lookup(env, k),
{
    lemma_find_last_no_key(env.scopes, bound, k, bound.len() - 1);
    assert((env.scopes + bound).len() - 1 == env.scopes.len() + bound.len() - 1);
}

// ------------------------------------------------ where errors come from (6)

/// The result of rendering `src` with `data` and the partials `ps` (names and
/// sources), as the specification says: a template that does not read is a
/// syntax error, then an interpolation where the output context forbids it
/// is a context error, then data that is not fit is a type error, then the
/// evaluation. (`api::render_source` is proved to give this.)
pub open spec fn render_spec(
    src: Seq<char>,
    data: Value,
    ps: Seq<(Seq<char>, Seq<char>)>,
    p: SPolicy,
) -> Result<Seq<char>, Error> {
    match parse_source(src) {
        Err(e) => Err(e),
        Ok(n) => if analyze_nodes(p, SHtml::Data, n) is None {
            Err(Error::Context)
        } else if !root_ok(data) {
            Err(Error::Type)
        } else {
            eval_nodes(start_env(root_of(data), pparse_seq(ps), p), SHtml::Data, n)
        },
    }
}

/// The only error the lexer gives is a syntax error.
pub proof fn lemma_lex_error_is_parse(cs: Seq<char>, i: int, acc: Seq<char>, out: Seq<STok>, e: Error)
    requires lex_from(cs, i, acc, out) == Err::<Seq<STok>, Error>(e),
    ensures e == Error::Parse,
    decreases cs.len() - i,
{
    reveal_with_fuel(lex_from, 2);
    if 0 <= i < cs.len() {
        if is_escape(cs, i) {
            lemma_lex_error_is_parse(cs, i + 5, acc.push('{').push('['), out, e);
        } else if is_open(cs, i) {
            if let Some(j) = find_close(cs, i + 2) {
                lemma_find_close(cs, i + 2);
                let (l, r, inner) = split_trim(cs.subrange(i + 2, j));
                lemma_lex_error_is_parse(cs, j + 2, Seq::empty(), flush(acc, out).push(STok::Tag(l, r, inner)), e);
            }
        } else {
            lemma_lex_error_is_parse(cs, i + 1, acc.push(cs[i]), out, e);
        }
    }
}

/// So the only error reading a template gives is a syntax error.
pub proof fn lemma_parse_error_is_parse(src: Seq<char>, e: Error)
    requires parse_source(src) == Err::<SNodes, Error>(e),
    ensures e == Error::Parse,
{
    if let Err(le) = lex(src) {
        lemma_lex_error_is_parse(src, 0, Seq::empty(), Seq::empty(), le);
    }
}

/// `render_parse_error_cases`: a syntax error is a template that does not read,
/// or the syntax error of a partial met during the evaluation.
pub proof fn render_parse_error_cases(src: Seq<char>, data: Value, ps: Seq<(Seq<char>, Seq<char>)>, p: SPolicy)
    requires render_spec(src, data, ps, p) == Err::<Seq<char>, Error>(Error::Parse),
    ensures
        parse_source(src) is Err
            || (exists|n: SNodes| parse_source(src) == Ok::<SNodes, Error>(n)
                && root_ok(data)
                && eval_nodes(start_env(root_of(data), pparse_seq(ps), p), SHtml::Data, n)
                    == Err::<Seq<char>, Error>(Error::Parse)),
{
    if let Ok(n) = parse_source(src) {
        assert(parse_source(src) == Ok::<SNodes, Error>(n));
    }
}

/// `render_context_before_data`: a template where the output context forbids
/// an interpolation is a context error, whatever the data is.
pub proof fn render_context_before_data(src: Seq<char>, data: Value, ps: Seq<(Seq<char>, Seq<char>)>, p: SPolicy, n: SNodes)
    requires parse_source(src) == Ok::<SNodes, Error>(n), analyze_nodes(p, SHtml::Data, n) is None,
    ensures render_spec(src, data, ps, p) == Err::<Seq<char>, Error>(Error::Context),
{
}

/// `render_data_error`: data that is not an object, or holds a number that is
/// not a safe integer, is a type error whenever the template reads and is
/// analyzed, and the template is not evaluated.
pub proof fn render_data_error(src: Seq<char>, data: Value, ps: Seq<(Seq<char>, Seq<char>)>, p: SPolicy, n: SNodes)
    requires parse_source(src) == Ok::<SNodes, Error>(n), analyze_nodes(p, SHtml::Data, n) is Some, !root_ok(data),
    ensures render_spec(src, data, ps, p) == Err::<Seq<char>, Error>(Error::Type),
{
}

/// `render_eval_error`: an undefined variable, a shadowing or an include error
/// comes only from the evaluation, after the template reads and the data is fit.
pub proof fn render_eval_error(src: Seq<char>, data: Value, ps: Seq<(Seq<char>, Seq<char>)>, p: SPolicy, e: Error)
    requires
        e == Error::UndefinedVariable || e == Error::Shadowing || e == Error::Include,
        render_spec(src, data, ps, p) == Err::<Seq<char>, Error>(e),
    ensures
        exists|n: SNodes| parse_source(src) == Ok::<SNodes, Error>(n)
            && root_ok(data)
            && eval_nodes(start_env(root_of(data), pparse_seq(ps), p), SHtml::Data, n) == Err::<Seq<char>, Error>(e),
{
    match parse_source(src) {
        Ok(n) => {
            assert(parse_source(src) == Ok::<SNodes, Error>(n));
        }
        Err(pe) => {
            lemma_parse_error_is_parse(src, pe);
        }
    }
}

} // verus!
