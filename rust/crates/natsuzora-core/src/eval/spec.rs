//! Evaluation, as the specification states it: a port of `Spec/Prim.lean`
//! and `Spec/Eval.lean` as functions (evaluation is deterministic), with the
//! lemmas about `include`'s termination measure. Nothing here runs.

#[cfg(verus_only)]
use crate::args::keys_distinct;
#[cfg(verus_only)]
use crate::text::*;
use crate::html::*;
use crate::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// `Env`: the root object, and the local bindings, innermost last.
pub ghost struct Env<'a> {
    pub root: Seq<(&'a str, Value<'a>)>,
    pub scopes: Seq<(Seq<char>, Value<'a>)>,
    /// The partials: name and parsed body (`None` if the source does not
    /// parse), the first match wins.
    pub partials: Seq<(Seq<char>, Option<SNodes>)>,
    /// The `include`s being evaluated, outermost first.
    pub stack: Seq<Seq<char>>,
    /// The policy (spec 4.7.7).
    pub policy: SPolicy,
}

/// The body of the first partial with this name (`Some(None)`: it does not parse).
pub open spec fn find_partial_from(ps: Seq<(Seq<char>, Option<SNodes>)>, name: Seq<char>, i: int)
    -> Option<Option<SNodes>>
    decreases ps.len() - i,
{
    if i < 0 || i >= ps.len() {
        None
    } else if ps[i].0 == name {
        Some(ps[i].1)
    } else {
        find_partial_from(ps, name, i + 1)
    }
}

pub open spec fn find_partial(ps: Seq<(Seq<char>, Option<SNodes>)>, name: Seq<char>) -> Option<Option<SNodes>> {
    find_partial_from(ps, name, 0)
}

/// The number of partials (counted by name, as listed) that are not on the
/// stack of `include`s in progress: what the evaluation's recursion through
/// `include` decreases (`remaining` in `formal/Natsuzora/Proofs.lean`).
pub open spec fn remaining_from(ps: Seq<(Seq<char>, Option<SNodes>)>, stack: Seq<Seq<char>>, i: int) -> nat
    decreases ps.len() - i,
{
    if i < 0 || i >= ps.len() {
        0
    } else {
        (if stack.contains(ps[i].0) { 0nat } else { 1nat }) + remaining_from(ps, stack, i + 1)
    }
}

pub open spec fn remaining(ps: Seq<(Seq<char>, Option<SNodes>)>, stack: Seq<Seq<char>>) -> nat {
    remaining_from(ps, stack, 0)
}

pub proof fn lemma_contains_push(s: Seq<Seq<char>>, name: Seq<char>, x: Seq<char>)
    ensures s.push(name).contains(x) == (s.contains(x) || x == name),
{
    if s.push(name).contains(x) {
        let i = choose|i: int| 0 <= i < s.push(name).len() && s.push(name)[i] == x;
        if i < s.len() {
            assert(s[i] == x);
        }
    }
    if s.contains(x) {
        let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
        assert(s.push(name)[i] == x);
    }
    if x == name {
        assert(s.push(name)[s.len() as int] == x);
    }
}

/// Putting a name on the stack never raises `remaining`.
pub proof fn lemma_remaining_push_le(
    ps: Seq<(Seq<char>, Option<SNodes>)>,
    stack: Seq<Seq<char>>,
    name: Seq<char>,
    i: int,
)
    ensures remaining_from(ps, stack.push(name), i) <= remaining_from(ps, stack, i),
    decreases ps.len() - i,
{
    if 0 <= i < ps.len() {
        lemma_contains_push(stack, name, ps[i].0);
        lemma_remaining_push_le(ps, stack, name, i + 1);
    }
}

/// A partial that is found has its name in the list.
pub proof fn lemma_find_partial_name(ps: Seq<(Seq<char>, Option<SNodes>)>, name: Seq<char>, i: int)
    requires find_partial_from(ps, name, i) is Some,
    ensures exists|k: int| i <= k < ps.len() && (#[trigger] ps[k]).0 == name,
    decreases ps.len() - i,
{
    if 0 <= i < ps.len() && ps[i].0 != name {
        lemma_find_partial_name(ps, name, i + 1);
    }
}

/// Putting on the stack the name of a partial that is listed and is not on it
/// lowers `remaining` (`remaining_lt`).
pub proof fn lemma_remaining_lt(
    ps: Seq<(Seq<char>, Option<SNodes>)>,
    stack: Seq<Seq<char>>,
    name: Seq<char>,
    i: int,
)
    requires
        0 <= i,
        exists|k: int| i <= k < ps.len() && (#[trigger] ps[k]).0 == name,
        !stack.contains(name),
    ensures remaining_from(ps, stack.push(name), i) < remaining_from(ps, stack, i),
    decreases ps.len() - i,
{
    lemma_contains_push(stack, name, ps[i].0);
    if ps[i].0 == name {
        lemma_remaining_push_le(ps, stack, name, i + 1);
    } else {
        let k = choose|k: int| i <= k < ps.len() && (#[trigger] ps[k]).0 == name;
        assert(k > i);
        lemma_remaining_lt(ps, stack, name, i + 1);
    }
}

/// `ArgsSpec`: the arguments are resolved left to right, in the caller's
/// scope, and the first failure stops.
pub open spec fn eval_args<'a>(
    env: Env,
    args: Seq<(Seq<char>, Seq<Seq<char>>)>,
    i: int,
) -> Result<Seq<(Seq<char>, Value<'a>)>, Error>
    decreases args.len() - i,
{
    if i < 0 || i >= args.len() {
        Ok(Seq::empty())
    } else {
        match resolve(env, args[i].1) {
            Err(e) => Err(e),
            Ok(v) => match eval_args(env, args, i + 1) {
                Err(e) => Err(e),
                Ok(rest) => Ok(seq![(args[i].0, v)] + rest),
            },
        }
    }
}

/// `Find`: the first binding with this key.
pub open spec fn find_from<'a>(kvs: Seq<(&'a str, Value<'a>)>, k: Seq<char>, i: int) -> Option<Value<'a>>
    decreases kvs.len() - i,
{
    if i < 0 || i >= kvs.len() {
        None
    } else if kvs[i].0@ == k {
        Some(kvs[i].1)
    } else {
        find_from(kvs, k, i + 1)
    }
}

pub open spec fn find<'a>(kvs: Seq<(&'a str, Value<'a>)>, k: Seq<char>) -> Option<Value<'a>> {
    find_from(kvs, k, 0)
}

/// The last binding with this key at an index <= i (the innermost).
pub open spec fn find_last<'a>(kvs: Seq<(Seq<char>, Value<'a>)>, k: Seq<char>, i: int) -> Option<Value<'a>>
    decreases i + 1,
{
    if i < 0 || i >= kvs.len() {
        None
    } else if kvs[i].0 == k {
        Some(kvs[i].1)
    } else {
        find_last(kvs, k, i - 1)
    }
}

/// `LookupSpec`: the innermost local scope first, then the root.
pub open spec fn lookup<'a>(env: Env, k: Seq<char>) -> Option<Value<'a>> {
    match find_last(env.scopes, k, env.scopes.len() - 1) {
        Some(v) => Some(v),
        None => find(env.root, k),
    }
}

/// `BindsSpec`: the name is already visible.
pub open spec fn binds(env: Env, name: Seq<char>) -> bool {
    find(env.root, name) is Some
        || exists|i: int| 0 <= i < env.scopes.len() && (#[trigger] env.scopes[i]).0 == name
}

/// `WalkSpec` from segment `i` of `path`.
pub open spec fn walk<'a>(v: Value, path: Seq<Seq<char>>, i: int) -> Result<Value<'a>, Error>
    decreases path.len() - i,
{
    if i < 0 || i >= path.len() {
        Ok(v)
    } else {
        match v {
            Value::Obj(kvs) => match find(kvs@, path[i]) {
                Some(w) => walk(w, path, i + 1),
                None => Err(Error::UndefinedVariable),
            },
            _ => Err(Error::Type),
        }
    }
}

/// `ResolveSpec`.
pub open spec fn resolve<'a>(env: Env, path: Seq<Seq<char>>) -> Result<Value<'a>, Error> {
    if path.len() == 0 {
        Err(Error::UndefinedVariable)
    } else {
        match lookup(env, path[0]) {
            None => Err(Error::UndefinedVariable),
            Some(v) => walk(v, path, 1),
        }
    }
}

/// `TruthySpec`.
pub open spec fn truthy(v: Value) -> bool {
    match v {
        Value::Null => false,
        Value::Bool(b) => b,
        Value::Int(i) => i != 0,
        Value::Str(s) => s@.len() > 0,
        Value::Arr(xs) => xs@.len() > 0,
        Value::Obj(kvs) => kvs@.len() > 0,
        Value::Float => true,
    }
}

/// `StringifySpec`.
pub open spec fn stringify(m: Modifier, v: Value) -> Result<Seq<char>, Error> {
    match v {
        Value::Str(s) => if m == Modifier::Required && s@.len() == 0 {
            Err(Error::Type)
        } else {
            Ok(s@)
        },
        Value::Int(i) => Ok(dec_int(i as int)),
        Value::Null => if m == Modifier::Nullable { Ok(Seq::empty()) } else { Err(Error::Type) },
        _ => Err(Error::Type),
    }
}

/// `PlainSpec` (`unsecure`).
pub open spec fn plain(v: Value) -> Result<Seq<char>, Error> {
    match v {
        Value::Str(s) => Ok(s@),
        Value::Int(i) => Ok(dec_int(i as int)),
        _ => Err(Error::Type),
    }
}

/// `Eval` for one node, output in the context `st`.
pub open spec fn eval_node(env: Env, st: SHtml, n: SNode) -> Result<Seq<char>, Error>
    decreases remaining(env.partials, env.stack), n, 2int,
{
    match n {
        SNode::Text(s) => Ok(s),
        SNode::Var(p, m) => match resolve(env, p) {
            Err(e) => Err(e),
            Ok(v) => match stringify(m, v) {
                Err(e) => Err(e),
                Ok(s) => if var_allowed(env.policy, st) && var_ok(env.policy, st, s) {
                    Ok(escape_seq(s))
                } else {
                    Err(Error::Context)
                },
            },
        },
        SNode::Unsecure(p) => match resolve(env, p) {
            Err(e) => Err(e),
            Ok(v) => plain(v),
        },
        SNode::If(p, t, e) => match resolve(env, p) {
            Err(er) => Err(er),
            Ok(v) => if truthy(v) {
                eval_nodes(env, st, *t)
            } else {
                match e {
                    Some(b) => eval_nodes(env, st, *b),
                    None => Ok(Seq::empty()),
                }
            },
        },
        SNode::Unless(p, b) => match resolve(env, p) {
            Err(er) => Err(er),
            Ok(v) => if truthy(v) { Ok(Seq::empty()) } else { eval_nodes(env, st, *b) },
        },
        SNode::Each(p, name, b) => match resolve(env, p) {
            Err(er) => Err(er),
            Ok(Value::Arr(xs)) => eval_each(env, each_entry(env.policy, st, *b), name, *b, xs@, 0, Seq::empty()),
            Ok(_) => Err(Error::Type),
        },
        // The arguments of an `include` are one scope, and a name is bound once in
        // a scope: a tree that binds one twice is not a template (the parser
        // refuses it, as a syntax error), and is refused here the same way.
        SNode::Include(name, args) => if !keys_distinct(args) {
            Err(Error::Parse)
        } else if env.stack.contains(name) {
            Err(Error::Include)
        } else {
            match find_partial(env.partials, name) {
                None => Err(Error::Include),
                Some(None) => Err(Error::Parse),
                Some(Some(body)) => if !partial_ok(env.policy, body) {
                    Err(Error::Context)
                } else {
                    match eval_args(env, args, 0) {
                        Err(e) => Err(e),
                        Ok(bound) => {
                            proof {
                                lemma_find_partial_name(env.partials, name, 0);
                                lemma_remaining_lt(env.partials, env.stack, name, 0);
                            }
                            eval_nodes(
                                Env {
                                    scopes: env.scopes + bound,
                                    stack: env.stack.push(name),
                                    ..env
                                },
                                SHtml::Data,
                                body,
                            )
                        },
                    }
                },
            }
        },
    }
}

/// `Eval` for a list of nodes: left to right, each in the context the
/// analysis leaves after the nodes before it, stopping at the first error.
pub open spec fn eval_nodes(env: Env, st: SHtml, ns: SNodes) -> Result<Seq<char>, Error>
    decreases remaining(env.partials, env.stack), ns, 0int,
{
    match ns {
        SNodes::Nil => Ok(Seq::empty()),
        SNodes::Cons(h, t) => match eval_node(env, st, *h) {
            Err(e) => Err(e),
            Ok(a) => match eval_nodes(env, after_node(env.policy, st, *h), *t) {
                Err(e) => Err(e),
                Ok(b) => Ok(a + b),
            },
        },
    }
}

/// `Eval` for the iterations of `each` from item `i`, with the output
/// of the earlier iterations in `acc`. A name that is already visible
/// is a shadowing error before the body (`each_shadow`). Every iteration is
/// evaluated in the context `st` (`eachEntry`).
pub open spec fn eval_each<'a>(
    env: Env,
    st: SHtml,
    name: Seq<char>,
    body: SNodes,
    items: Seq<Value<'a>>,
    i: int,
    acc: Seq<char>,
) -> Result<Seq<char>, Error>
    decreases remaining(env.partials, env.stack), body, items.len() - i,
{
    if i < 0 || i >= items.len() {
        Ok(acc)
    } else if binds(env, name) {
        Err(Error::Shadowing)
    } else {
        let inner = Env { scopes: env.scopes.push((name, items[i])), ..env };
        match eval_nodes(inner, st, body) {
            Err(e) => Err(e),
            Ok(a) => eval_each(env, st, name, body, items, i + 1, acc + a),
        }
    }
}

/// `eval_nodes`, with the output of the nodes before `ns` in `acc` (`st` is
/// the context at `ns`): the executable code goes along the list node by node
/// (a long list must not use a stack frame for each node), and this is the
/// state it is in.
pub open spec fn eval_nodes_from(env: Env, st: SHtml, ns: SNodes, acc: Seq<char>) -> Result<Seq<char>, Error>
    decreases ns,
{
    match ns {
        SNodes::Nil => Ok(acc),
        SNodes::Cons(h, t) => match eval_node(env, st, *h) {
            Err(e) => Err(e),
            Ok(a) => eval_nodes_from(env, after_node(env.policy, st, *h), *t, acc + a),
        },
    }
}

/// Going along the list with the output so far gives what `eval_nodes` gives,
/// after that output.
pub proof fn lemma_eval_nodes_from(env: Env, st: SHtml, ns: SNodes, acc: Seq<char>)
    ensures
        eval_nodes_from(env, st, ns, acc) == match eval_nodes(env, st, ns) {
            Ok(b) => Ok::<Seq<char>, Error>(acc + b),
            Err(e) => Err::<Seq<char>, Error>(e),
        },
    decreases ns,
{
    reveal_with_fuel(eval_nodes, 2);
    reveal_with_fuel(eval_nodes_from, 2);
    match ns {
        SNodes::Nil => {
            assert(acc + Seq::<char>::empty() =~= acc);
        }
        SNodes::Cons(h, t) => {
            if let Ok(a) = eval_node(env, st, *h) {
                lemma_eval_nodes_from(env, after_node(env.policy, st, *h), *t, acc + a);
                if let Ok(b) = eval_nodes(env, after_node(env.policy, st, *h), *t) {
                    assert(acc + (a + b) =~= acc + a + b);
                }
            }
        }
    }
}

} // verus!
