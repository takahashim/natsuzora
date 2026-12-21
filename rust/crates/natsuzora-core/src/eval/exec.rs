//! Evaluation, as the code runs it: the renderer, proved equal to the
//! specification in `spec.rs` (seen through `view.rs`).

use super::failure::*;
use super::spec::*;
use super::view::*;
use crate::args::*;
use crate::html::*;
use crate::text::*;
use crate::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// First binding with this key.
pub fn find_exec<'a>(kvs: &'a Vec<(&'a str, Value<'a>)>, k: &str) -> (r: Option<&'a Value<'a>>)
    ensures
        match r {
            Some(v) => find(kvs@, k@) == Some(*v),
            None => find(kvs@, k@) is None,
        },
{
    let mut i = 0;
    while i < kvs.len()
        invariant
            0 <= i <= kvs@.len(),
            find(kvs@, k@) == find_from(kvs@, k@, i as int),
        decreases kvs@.len() - i,
    {
        if kvs[i].0 == k {
            return Some(&kvs[i].1);
        }
        i += 1;
    }
    None
}

/// `lookup`, over the executable state.
pub fn lookup_exec<'a>(
    Ghost(env): Ghost<Env>,
    root: &'a Vec<(&'a str, Value<'a>)>,
    scopes: &Vec<(&'a str, &'a Value<'a>)>,
    k: &str,
) -> (r: Option<&'a Value<'a>>)
    requires env.root == root@, env.scopes == ds(scopes@),
    ensures
        match r {
            Some(v) => lookup(env, k@) == Some(*v),
            None => lookup(env, k@) is None,
        },
{
    let mut i = scopes.len();
    while i > 0
        invariant
            0 <= i <= scopes@.len(),
            env.root == root@,
            env.scopes == ds(scopes@),
            lookup(env, k@) == (match find_last(ds(scopes@), k@, i as int - 1) {
                Some(v) => Some(v),
                None => find(root@, k@),
            }),
        decreases i,
    {
        i -= 1;
        if scopes[i].0 == k {
            return Some(scopes[i].1);
        }
    }
    find_exec(root, k)
}

/// `binds`, over the executable state.
pub fn binds_exec<'a>(
    Ghost(env): Ghost<Env>,
    root: &'a Vec<(&'a str, Value<'a>)>,
    scopes: &Vec<(&'a str, &'a Value<'a>)>,
    name: &str,
) -> (r: bool)
    requires env.root == root@, env.scopes == ds(scopes@),
    ensures r == binds(env, name@),
{
    if let Some(_) = find_exec(root, name) {
        return true;
    }
    let mut i = 0;
    while i < scopes.len()
        invariant
            0 <= i <= scopes@.len(),
            env.root == root@,
            env.scopes == ds(scopes@),
            find(env.root, name@) is None,
            forall|j: int| 0 <= j < i ==> (#[trigger] ds(scopes@)[j]).0 != name@,
        decreases scopes@.len() - i,
    {
        if scopes[i].0 == name {
            assert(ds(scopes@).len() == scopes@.len());
            assert(ds(scopes@)[i as int].0 == name@);
            assert(env.scopes[i as int].0 == name@);
            assert(exists|j: int| 0 <= j < env.scopes.len() && (#[trigger] env.scopes[j]).0 == name@);
            assert(binds(env, name@));
            return true;
        }
        i += 1;
    }
    false
}

/// `walk`, from segment `i` of `path`.
pub fn walk_exec<'a>(v: &'a Value<'a>, path: &Vec<String>, i: usize) -> (r: Result<&'a Value<'a>, Error>)
    requires i <= path@.len(),
    ensures
        match r {
            Ok(w) => walk(*v, view_path(path@), i as int) == Ok::<Value, Error>(*w),
            Err(e) => walk(*v, view_path(path@), i as int) == Err::<Value, Error>(e),
        },
{
    let mut cur = v;
    let mut j = i;
    while j < path.len()
        invariant
            i <= j <= path@.len(),
            walk(*v, view_path(path@), i as int) == walk(*cur, view_path(path@), j as int),
        decreases path@.len() - j,
    {
        match cur {
            Value::Obj(kvs) => match find_exec(kvs, path[j].as_str()) {
                Some(w) => {
                    cur = w;
                }
                None => {
                    return Err(Error::UndefinedVariable);
                }
            },
            _ => {
                return Err(Error::Type);
            }
        }
        j += 1;
    }
    Ok(cur)
}

/// `resolve`.
pub fn resolve_exec<'a>(
    Ghost(env): Ghost<Env>,
    root: &'a Vec<(&'a str, Value<'a>)>,
    scopes: &Vec<(&'a str, &'a Value<'a>)>,
    path: &Vec<String>,
) -> (r: Result<&'a Value<'a>, Error>)
    requires env.root == root@, env.scopes == ds(scopes@),
    ensures
        match r {
            Ok(w) => resolve(env, view_path(path@)) == Ok::<Value, Error>(*w),
            Err(e) => resolve(env, view_path(path@)) == Err::<Value, Error>(e),
        },
{
    if path.len() == 0 {
        return Err(Error::UndefinedVariable);
    }
    match lookup_exec(Ghost(env), root, scopes, path[0].as_str()) {
        None => Err(Error::UndefinedVariable),
        Some(v) => walk_exec(v, path, 1),
    }
}



/// Executable truthiness.
pub fn truthy_exec(v: &Value) -> (r: bool)
    ensures r == truthy(*v),
{
    match v {
        Value::Null => false,
        Value::Bool(b) => *b,
        Value::Int(i) => *i != 0,
        Value::Str(s) => !s.is_empty(),
        Value::Arr(xs) => xs.len() > 0,
        Value::Obj(kvs) => kvs.len() > 0,
        Value::Float => true,
    }
}





pub fn stack_contains(stack: &Vec<&str>, name: &str) -> (r: bool)
    ensures r == sview(stack@).contains(name@),
{
    let mut k = 0;
    while k < stack.len()
        invariant
            k <= stack@.len(),
            forall|m: int| 0 <= m < k ==> sview(stack@)[m] != name@,
        decreases stack@.len() - k,
    {
        if stack[k] == name {
            proof { assert(sview(stack@)[k as int] == name@); }
            return true;
        }
        k += 1;
    }
    proof {
        assert(forall|m: int| 0 <= m < sview(stack@).len() ==> sview(stack@)[m] != name@);
    }
    false
}

/// The first partial with this name: its parsed body with its annotations,
/// or `None` if it does not parse.
pub fn find_partial_exec<'p>(
    Ghost(pol): Ghost<SPolicy>,
    partials: &Vec<PartialRef<'p>>,
    name: &String,
) -> (r: Option<Option<(&'p Nodes, Option<&'p Vec<Ann>>)>>)
    requires partials_ok(pol, partials@),
    ensures
        match r {
            Some(p) => find_partial(pview(partials@), name@) == Some(match p {
                Some(n) => Some(view_nodes(*n.0)),
                None => None,
            }) && match p {
                Some(n) => (n.1 is Some) == partial_ok(pol, view_nodes(*n.0))
                    && (n.1 is Some ==> ann_list_ok(pol, SHtml::Data, view_nodes(*n.0), n.1->Some_0@, 0)),
                None => true,
            },
            None => find_partial(pview(partials@), name@) is None,
        },
{
    let mut k = 0;
    while k < partials.len()
        invariant
            k <= partials@.len(),
            partials_ok(pol, partials@),
            find_partial(pview(partials@), name@) == find_partial_from(pview(partials@), name@, k as int),
        decreases partials@.len() - k,
    {
        if partials[k].0 == name.as_str() {
            proof { let _ = partials@[k as int]; }
            return Some(partials[k].1);
        }
        k += 1;
    }
    None
}

/// The arguments resolved so far agree with the specification's prefix.
pub proof fn lemma_args_prefix<'a>(
    env: Env,
    args: Seq<(Seq<char>, Seq<Seq<char>>)>,
    bound: Seq<(Seq<char>, Value<'a>)>,
    i: int,
)
    requires
        0 <= i <= args.len(),
        bound.len() == i,
        forall|m: int| 0 <= m < i ==> (#[trigger] args[m]).0 == bound[m].0
            && resolve(env, args[m].1) == Ok::<Value, Error>(bound[m].1),
    ensures
        eval_args(env, args, 0) == match eval_args(env, args, i) {
            Err(e) => Err::<Seq<(Seq<char>, Value<'a>)>, Error>(e),
            Ok(rest) => Ok(bound + rest),
        },
    decreases i,
{
    if i == 0 {
        match eval_args(env, args, 0) {
            Ok(rest) => { assert(bound + rest =~= rest); }
            Err(_) => {}
        }
    } else {
        let b0 = bound.drop_last();
        lemma_args_prefix(env, args, b0, i - 1);
        reveal_with_fuel(eval_args, 2);
        match eval_args(env, args, i) {
            Ok(rest) => {
                assert(b0 + seq![bound[i - 1]] + rest =~= bound + rest);
                assert(bound[i - 1] == (args[i - 1].0, bound[i - 1].1));
                assert(seq![(args[i - 1].0, bound[i - 1].1)] + rest =~= seq![bound[i - 1]] + rest);
                assert(b0 + (seq![bound[i - 1]] + rest) =~= bound + rest);
            }
            Err(_) => {}
        }
    }
}

/// The arguments of an `include`, resolved left to right in the caller's scope.
pub fn resolve_args_exec<'a>(
    Ghost(env): Ghost<Env>,
    root: &'a Vec<(&'a str, Value<'a>)>,
    scopes: &Vec<(&'a str, &'a Value<'a>)>,
    args: &'a Vec<(String, Vec<String>)>,
) -> (r: Result<Vec<(&'a str, &'a Value<'a>)>, Error>)
    requires env.root == root@, env.scopes == ds(scopes@),
    ensures
        match r {
            Ok(b) => eval_args(env, view_args(args@), 0) == Ok::<Seq<(Seq<char>, Value<'a>)>, Error>(ds(b@)),
            Err(e) => eval_args(env, view_args(args@), 0) == Err::<Seq<(Seq<char>, Value<'a>)>, Error>(e),
        },
{
    let ghost av = view_args(args@);
    let mut bound: Vec<(&'a str, &'a Value<'a>)> = Vec::new();
    proof { assert(ds(bound@) =~= Seq::<(Seq<char>, Value<'a>)>::empty()); }
    let mut i = 0;
    while i < args.len()
        invariant
            i <= args@.len(),
            av == view_args(args@),
            env.root == root@,
            env.scopes == ds(scopes@),
            bound@.len() == i,
            forall|m: int| 0 <= m < i ==> (#[trigger] av[m]).0 == ds(bound@)[m].0
                && resolve(env, av[m].1) == Ok::<Value, Error>(ds(bound@)[m].1),
        decreases args@.len() - i,
    {
        match resolve_exec(Ghost(env), root, scopes, &args[i].1) {
            Err(e) => {
                proof {
                    lemma_args_prefix(env, av, ds(bound@), i as int);
                    reveal_with_fuel(eval_args, 2);
                }
                return Err(e);
            }
            Ok(v) => {
                let name = args[i].0.as_str();
                let ghost before = ds(bound@);
                bound.push((name, v));
                proof {
                    assert(ds(bound@) =~= before.push((av[i as int].0, *v)));
                    assert(forall|m: int| 0 <= m < i + 1 ==> (#[trigger] av[m]).0 == ds(bound@)[m].0
                        && resolve(env, av[m].1) == Ok::<Value, Error>(ds(bound@)[m].1));
                }
            }
        }
        i += 1;
    }
    proof {
        lemma_args_prefix(env, av, ds(bound@), args@.len() as int);
        reveal_with_fuel(eval_args, 2);
        assert(ds(bound@) + Seq::<(Seq<char>, Value<'a>)>::empty() =~= ds(bound@));
    }
    Ok(bound)
}



/// What a render reads and never changes: the root object, the parsed
/// partials and the policy.
pub struct Ctx<'a, 'p> {
    pub root: &'a Vec<(&'a str, Value<'a>)>,
    pub partials: &'p Vec<PartialRef<'a>>,
    pub policy: &'p Policy,
}

/// The specification's environment for the context and the frames.
pub open spec fn cx_env<'a, 'p>(
    cx: Ctx<'a, 'p>,
    scopes: Seq<(&'a str, &'a Value<'a>)>,
    stack: Seq<&str>,
) -> Env<'a> {
    env_of(cx.root@, cx.partials@, scopes, stack, policy_view(*cx.policy))
}

/// What a render changes as it goes: the local bindings (innermost last) and
/// the `include`s being evaluated (outermost first).
pub struct Frames<'a> {
    pub scopes: Vec<(&'a str, &'a Value<'a>)>,
    pub stack: Vec<&'a str>,
    /// Where the first (innermost) failure happened. Not part of the
    /// specification: see `Failure`.
    pub failure: Option<Failure<'a>>,
}

/// Remember the node a failure happened at, unless one is remembered.
///
/// **Trusted** only in that nothing is proved about the record: the body
/// reads the scopes and the stack and writes `failure`, and the
/// specification says they are left as they were.
#[verifier::external_body]
fn record_failure<'a>(fr: &mut Frames<'a>, node: &'a Node)
    ensures
        final(fr).scopes@ == old(fr).scopes@,
        final(fr).stack@ == old(fr).stack@,
{
    if fr.failure.is_none() {
        fr.failure = Some(Failure {
            node,
            scopes: fr.scopes.clone(),
            stack: fr.stack.clone(),
        });
    }
}

/// An interpolation's string `s`, checked where it stands (`check`), escaped
/// and appended to `out`.
fn emit_var(p: &Policy, c: &Check, s: &str, out: &mut String) -> (r: Result<(), Error>)
    ensures
        match r {
            Ok(()) => check_ok(policy_view(*p), check_view(*c), s@) && final(out)@ == old(out)@ + escape_seq(s@),
            Err(e) => e == Error::Context && !check_ok(policy_view(*p), check_view(*c), s@),
        },
{
    if !matches!(c, Check::Plain) && !check_ok_exec(p, c, s) {
        return Err(Error::Context);
    }
    escape_into(out, s);
    Ok(())
}

/// Render one node, appending to `out`. On `Err`, `out` is unspecified.
pub fn eval_node_exec<'a>(
    cx: &Ctx<'a, '_>,
    fr: &mut Frames<'a>,
    n: &'a Node,
    ann: &'a Ann,
    Ghost(st): Ghost<SHtml>,
    out: &mut String,
) -> (r: Result<(), Error>)
    requires
        partials_ok(policy_view(*cx.policy), cx.partials@),
        ann_node_ok(policy_view(*cx.policy), st, view_node(*n), *ann),
    ensures
        final(fr).scopes@ == old(fr).scopes@,
        final(fr).stack@ == old(fr).stack@,
        agrees(
            eval_node(cx_env(*cx, old(fr).scopes@, old(fr).stack@), st, view_node(*n)),
            r,
            old(out)@,
            final(out)@,
        ),
    decreases remaining(pview(cx.partials@), sview(fr.stack@)), *n, 2int,
{
    let ghost pol = policy_view(*cx.policy);
    match n {
        Node::Text(s) => {
            out.push_str(s.as_str());
            Ok(())
        }
        Node::Var(p, m) => {
            let c = match ann {
                Ann::Var(c) => c,
                _ => {
                    proof { assert(false); }
                    return Err(Error::Context);
                }
            };
            let v = match resolve_exec(Ghost(cx_env(*cx, fr.scopes@, fr.stack@)), cx.root, &fr.scopes, p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            match v {
                Value::Str(s) => {
                    if matches!(*m, Modifier::Required) && s.is_empty() {
                        return Err(Error::Type);
                    }
                    proof { lemma_check_of_allowed(pol, st, s@); }
                    emit_var(cx.policy, c, s, out)
                }
                Value::Int(i) => {
                    if matches!(c, Check::Plain) {
                        // The common case, without a copy: digits escape to themselves.
                        push_dec_int(out, *i);
                        proof {
                            escape_dec_int(*i as int);
                            lemma_check_of_allowed(pol, st, dec_int(*i as int));
                        }
                        return Ok(());
                    }
                    let mut t = String::new();
                    push_dec_int(&mut t, *i);
                    proof {
                        assert(t@ =~= dec_int(*i as int));
                        lemma_check_of_allowed(pol, st, t@);
                    }
                    emit_var(cx.policy, c, t.as_str(), out)
                }
                Value::Null => {
                    if matches!(*m, Modifier::Nullable) {
                        let t = String::new();
                        proof {
                            assert(t@ =~= Seq::<char>::empty());
                            lemma_check_of_allowed(pol, st, t@);
                        }
                        emit_var(cx.policy, c, t.as_str(), out)
                    } else {
                        Err(Error::Type)
                    }
                }
                _ => Err(Error::Type),
            }
        }
        Node::Unsecure(p) => {
            let v = match resolve_exec(Ghost(cx_env(*cx, fr.scopes@, fr.stack@)), cx.root, &fr.scopes, p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            match v {
                Value::Str(s) => {
                    out.push_str(s);
                    Ok(())
                }
                Value::Int(i) => {
                    push_dec_int(out, *i);
                    Ok(())
                }
                _ => Err(Error::Type),
            }
        }
        Node::If(p, t, e) => {
            let (at, ae) = match ann {
                Ann::If(at, ae) => (at, ae),
                _ => {
                    proof { assert(false); }
                    return Err(Error::Context);
                }
            };
            let v = match resolve_exec(Ghost(cx_env(*cx, fr.scopes@, fr.stack@)), cx.root, &fr.scopes, p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if truthy_exec(v) {
                eval_nodes_exec(cx, fr, &**t, at, Ghost(st), out)
            } else {
                match e {
                    Some(b) => match ae {
                        Some(ab) => eval_nodes_exec(cx, fr, &**b, ab, Ghost(st), out),
                        None => {
                            proof { assert(false); }
                            Err(Error::Context)
                        }
                    },
                    None => Ok(()),
                }
            }
        }
        Node::Unless(p, b) => {
            let ab = match ann {
                Ann::Unless(ab) => ab,
                _ => {
                    proof { assert(false); }
                    return Err(Error::Context);
                }
            };
            let v = match resolve_exec(Ghost(cx_env(*cx, fr.scopes@, fr.stack@)), cx.root, &fr.scopes, p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if truthy_exec(v) { Ok(()) } else { eval_nodes_exec(cx, fr, &**b, ab, Ghost(st), out) }
        }
        Node::Each(p, name, b) => {
            let ab = match ann {
                Ann::Each(ab) => ab,
                _ => {
                    proof { assert(false); }
                    return Err(Error::Context);
                }
            };
            let v = match resolve_exec(Ghost(cx_env(*cx, fr.scopes@, fr.stack@)), cx.root, &fr.scopes, p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            match v {
                Value::Arr(xs) => eval_each_exec(cx, fr, name, &**b, ab, Ghost(each_entry(pol, st, view_nodes(**b))), xs, out),
                _ => Err(Error::Type),
            }
        }
        Node::Include(_, _) => eval_include_exec(cx, fr, n, Ghost(st), out),
    }
}

/// Render a list of nodes, one node after the other.
#[verifier::rlimit(30)]
pub fn eval_nodes_exec<'a>(
    cx: &Ctx<'a, '_>,
    fr: &mut Frames<'a>,
    ns: &'a Nodes,
    anns: &'a Vec<Ann>,
    Ghost(st): Ghost<SHtml>,
    out: &mut String,
) -> (r: Result<(), Error>)
    requires
        partials_ok(policy_view(*cx.policy), cx.partials@),
        ann_list_ok(policy_view(*cx.policy), st, view_nodes(*ns), anns@, 0),
    ensures
        final(fr).scopes@ == old(fr).scopes@,
        final(fr).stack@ == old(fr).stack@,
        agrees(
            eval_nodes(cx_env(*cx, old(fr).scopes@, old(fr).stack@), st, view_nodes(*ns)),
            r,
            old(out)@,
            final(out)@,
        ),
    decreases remaining(pview(cx.partials@), sview(fr.stack@)), *ns, 0int,
{
    let ghost pol = policy_view(*cx.policy);
    let ghost env = cx_env(*cx, fr.scopes@, fr.stack@);
    let ghost start = eval_nodes_from(env, st, view_nodes(*ns), Seq::<char>::empty());
    let ghost old_out = out@;
    let ghost mut acc: Seq<char> = Seq::empty();
    let ghost mut cst: SHtml = st;
    proof {
        lemma_eval_nodes_from(env, st, view_nodes(*ns), Seq::empty());
    }
    let mut cur: &Nodes = ns;
    let mut i: usize = 0;
    let _n_anns = anns.len();
    loop
        invariant
            _n_anns == anns@.len(),
            pol == policy_view(*cx.policy),
            partials_ok(pol, cx.partials@),
            fr.scopes@ == old(fr).scopes@,
            fr.stack@ == old(fr).stack@,
            env == cx_env(*cx, old(fr).scopes@, old(fr).stack@),
            env.policy == pol,
            old_out == old(out)@,
            out@ == old_out + acc,
            *cur == *ns || decreases_to!(*ns => *cur),
            i <= anns@.len(),
            ann_list_ok(pol, cst, view_nodes(*cur), anns@, i as int),
            eval_nodes_from(env, cst, view_nodes(*cur), acc) == start,
            start == eval_nodes_from(
                cx_env(*cx, old(fr).scopes@, old(fr).stack@),
                st,
                view_nodes(*ns),
                Seq::<char>::empty(),
            ),
            start == match eval_nodes(env, st, view_nodes(*ns)) {
                Ok(b) => Ok::<Seq<char>, Error>(Seq::<char>::empty() + b),
                Err(e) => Err::<Seq<char>, Error>(e),
            },
        decreases *cur,
    {
        match cur {
            Nodes::Nil => {
                proof {
                    reveal_with_fuel(eval_nodes_from, 2);
                    reveal_with_fuel(view_nodes, 2);
                    // Nothing left: the output is the evaluation's.
                    assert(view_nodes(*cur) == SNodes::Nil);
                    assert(start == Ok::<Seq<char>, Error>(acc));
                    assert(eval_nodes(env, st, view_nodes(*ns)) is Ok);
                    let b = eval_nodes(env, st, view_nodes(*ns))->Ok_0;
                    assert(Seq::<char>::empty() + b =~= b);
                    assert(acc == b);
                    assert(out@ =~= old_out + b);
                }
                return Ok(());
            }
            Nodes::Cons(h, t) => {
                proof {
                    reveal_with_fuel(eval_nodes_from, 2);
                    assert(decreases_to!(*cur => **h));
                    assert(decreases_to!(*ns => **h));
                    assert(view_nodes(*cur) == SNodes::Cons(Box::new(view_node(**h)), Box::new(view_nodes(**t))));
                }
                let ghost before = out@;
                match eval_node_exec(cx, fr, &**h, &anns[i], Ghost(cst), out) {
                    Err(e) => {
                        proof {
                            assert(eval_node(env, cst, view_node(**h)) == Err::<Seq<char>, Error>(e));
                            assert(start == Err::<Seq<char>, Error>(e));
                        }
                        record_failure(fr, &**h);
                        return Err(e);
                    }
                    Ok(()) => {
                        proof {
                            let a = eval_node(env, cst, view_node(**h))->Ok_0;
                            assert(out@ =~= before + a);
                            assert(out@ =~= old_out + (acc + a));
                            acc = acc + a;
                            cst = after_node(pol, cst, view_node(**h));
                            assert(decreases_to!(*cur => **t));
                            assert(decreases_to!(*ns => **t));
                        }
                        cur = &**t;
                        i += 1;
                    }
                }
            }
        }
    }
}

/// The iterations of `each`, each in the context `st`.
pub fn eval_each_exec<'a>(
    cx: &Ctx<'a, '_>,
    fr: &mut Frames<'a>,
    name: &'a String,
    body: &'a Nodes,
    anns: &'a Vec<Ann>,
    Ghost(st): Ghost<SHtml>,
    items: &'a Vec<Value<'a>>,
    out: &mut String,
) -> (r: Result<(), Error>)
    requires
        partials_ok(policy_view(*cx.policy), cx.partials@),
        ann_list_ok(policy_view(*cx.policy), st, view_nodes(*body), anns@, 0),
    ensures
        final(fr).scopes@ == old(fr).scopes@,
        final(fr).stack@ == old(fr).stack@,
        agrees(
            eval_each(
                cx_env(*cx, old(fr).scopes@, old(fr).stack@),
                st,
                name@,
                view_nodes(*body),
                items@,
                0,
                Seq::empty(),
            ),
            r,
            old(out)@,
            final(out)@,
        ),
    decreases remaining(pview(cx.partials@), sview(fr.stack@)), *body, 1int,
{
    let ghost env = cx_env(*cx, fr.scopes@, fr.stack@);
    let ghost start = eval_each(env, st, name@, view_nodes(*body), items@, 0, Seq::<char>::empty());
    let ghost old_out = out@;
    let ghost mut acc: Seq<char> = Seq::empty();
    let mut i = 0;
    while i < items.len()
        invariant
            i <= items@.len(),
            partials_ok(policy_view(*cx.policy), cx.partials@),
            ann_list_ok(policy_view(*cx.policy), st, view_nodes(*body), anns@, 0),
            fr.scopes@ == old(fr).scopes@,
            fr.stack@ == old(fr).stack@,
            env == cx_env(*cx, old(fr).scopes@, old(fr).stack@),
            out@ == old_out + acc,
            eval_each(env, st, name@, view_nodes(*body), items@, i as int, acc) == start,
            start == eval_each(
                cx_env(*cx, old(fr).scopes@, old(fr).stack@),
                st,
                name@,
                view_nodes(*body),
                items@,
                0,
                Seq::<char>::empty(),
            ),
        decreases items@.len() - i,
    {
        proof { reveal_with_fuel(eval_each, 2); }
        if binds_exec(Ghost(env), cx.root, &fr.scopes, name.as_str()) {
            return Err(Error::Shadowing);
        }
        fr.scopes.push((name.as_str(), &items[i]));
        proof {
            assert(ds(fr.scopes@) =~= ds(old(fr).scopes@).push((name@, items@[i as int])));
        }
        let ghost before = out@;
        let r = eval_nodes_exec(cx, fr, body, anns, Ghost(st), out);
        fr.scopes.pop();
        proof {
            assert(fr.scopes@ =~= old(fr).scopes@);
        }
        match r {
            Err(e) => {
                proof {
                    let inner = Env { scopes: env.scopes.push((name@, items@[i as int])), ..env };
                    assert(eval_nodes(inner, st, view_nodes(*body)) == Err::<Seq<char>, Error>(e));
                    assert(!binds(env, name@));
                    reveal_with_fuel(eval_each, 2);
                }
                return Err(e);
            }
            Ok(()) => {}
        }
        proof {
            let inner = Env { scopes: env.scopes.push((name@, items@[i as int])), ..env };
            let a = out@.subrange(before.len() as int, out@.len() as int);
            assert(eval_nodes(inner, st, view_nodes(*body)) is Ok);
            assert(out@ =~= before + a);
            assert(a == eval_nodes(inner, st, view_nodes(*body))->Ok_0);
            assert(out@ =~= old_out + (acc + a));
            acc = acc + a;
        }
        i += 1;
    }
    Ok(())
}

/// The names of the arguments of an `include` are all different.
pub fn args_distinct_exec(args: &Vec<(String, Vec<String>)>) -> (r: bool)
    ensures r == keys_distinct(view_args(args@)),
{
    let r = distinct_keys(args);
    proof {
        let av = view_args(args@);
        if r {
            assert forall|a: int, b: int| 0 <= a < b < av.len() implies (#[trigger] av[a]).0 != (#[trigger] av[b]).0 by {
                assert(args@[a].0.key() != args@[b].0.key());
            }
        } else {
            let (x, y) = choose|x: int, y: int| 0 <= x < y < args@.len() && args@[x].0.key() == args@[y].0.key();
            assert(av[x].0 == av[y].0);
        }
    }
    r
}

/// `include`: the partial is read, its arguments are bound in a new scope,
/// and its body is rendered with the partial's name on the stack, from the
/// text state.
pub fn eval_include_exec<'a>(
    cx: &Ctx<'a, '_>,
    fr: &mut Frames<'a>,
    n: &'a Node,
    Ghost(st): Ghost<SHtml>,
    out: &mut String,
) -> (r: Result<(), Error>)
    requires n is Include, partials_ok(policy_view(*cx.policy), cx.partials@),
    ensures
        final(fr).scopes@ == old(fr).scopes@,
        final(fr).stack@ == old(fr).stack@,
        agrees(
            eval_node(cx_env(*cx, old(fr).scopes@, old(fr).stack@), st, view_node(*n)),
            r,
            old(out)@,
            final(out)@,
        ),
    decreases remaining(pview(cx.partials@), sview(fr.stack@)), *n, 1int,
{
    let (name, args) = match n {
        Node::Include(name, args) => (name, args),
        _ => return Err(Error::Include),
    };
    let ghost env = cx_env(*cx, fr.scopes@, fr.stack@);
    let ghost pol = policy_view(*cx.policy);
    if !args_distinct_exec(args) {
        return Err(Error::Parse);
    }
    if stack_contains(&fr.stack, name) {
        return Err(Error::Include);
    }
    let found = match find_partial_exec(Ghost(pol), cx.partials, name) {
        Some(p) => p,
        None => return Err(Error::Include),
    };
    let (body, anns) = match found {
        Some((b, a)) => (b, a),
        None => return Err(Error::Parse),
    };
    let anns: &Vec<Ann> = match anns {
        Some(a) => a,
        None => return Err(Error::Context),
    };
    let bound = match resolve_args_exec(Ghost(env), cx.root, &fr.scopes, args) {
        Ok(b) => b,
        Err(e) => return Err(e),
    };
    let base = fr.scopes.len();
    let mut bound = bound;
    let ghost bound_view = ds(bound@);
    fr.scopes.append(&mut bound);
    fr.stack.push(name.as_str());
    proof {
        assert(ds(fr.scopes@) =~= ds(old(fr).scopes@) + bound_view);
        assert(sview(fr.stack@) =~= sview(old(fr).stack@).push(name@));
        // The partial is listed and not on the stack, so `remaining` goes down.
        lemma_find_partial_name(pview(cx.partials@), name@, 0);
        lemma_remaining_lt(pview(cx.partials@), sview(old(fr).stack@), name@, 0);
    }
    let r = eval_nodes_exec(cx, fr, body, anns, Ghost(SHtml::Data), out);
    fr.stack.pop();
    let mut k = fr.scopes.len();
    while k > base
        invariant
            base <= k <= fr.scopes@.len(),
            fr.scopes@.len() == k,
            base == old(fr).scopes@.len(),
            fr.scopes@ == old(fr).scopes@ + fr.scopes@.subrange(base as int, k as int),
        decreases k,
    {
        fr.scopes.pop();
        k -= 1;
    }
    proof {
        assert(fr.scopes@ =~= old(fr).scopes@);
        assert(fr.stack@ =~= old(fr).stack@);
    }
    r
}

/// Render `nodes`, analyzed with the annotations `anns`, against the root
/// object `root`, with these partials and this policy.
///
/// The result is the string the specification (`eval_nodes`) gives,
/// or the error it gives; for an error, where it happened is recorded too.
pub fn render_detailed<'a>(
    root: &'a Vec<(&'a str, Value<'a>)>,
    partials: &Vec<PartialRef<'a>>,
    policy: &Policy,
    nodes: &'a Nodes,
    anns: &'a Vec<Ann>,
) -> (r: Result<String, Failed<'a>>)
    requires
        partials_ok(policy_view(*policy), partials@),
        ann_list_ok(policy_view(*policy), SHtml::Data, view_nodes(*nodes), anns@, 0),
    ensures
        match r {
            Ok(s) => eval_nodes(start_env(root@, pview(partials@), policy_view(*policy)), SHtml::Data, view_nodes(*nodes))
                == Ok::<Seq<char>, Error>(s@),
            Err(f) => eval_nodes(start_env(root@, pview(partials@), policy_view(*policy)), SHtml::Data, view_nodes(*nodes))
                == Err::<Seq<char>, Error>(f.kind),
        },
{
    let cx = Ctx { root, partials, policy };
    let mut fr = Frames { scopes: Vec::new(), stack: Vec::new(), failure: None };
    let mut out = String::new();
    proof {
        assert(ds(fr.scopes@) =~= Seq::<(Seq<char>, Value<'a>)>::empty());
        assert(sview(fr.stack@) =~= Seq::<Seq<char>>::empty());
        assert(cx_env(cx, fr.scopes@, fr.stack@) == start_env(root@, pview(partials@), policy_view(*policy)));
    }
    match eval_nodes_exec(&cx, &mut fr, nodes, anns, Ghost(SHtml::Data), &mut out) {
        Ok(()) => {
            proof {
                assert(out@ =~= Seq::<char>::empty() + eval_nodes(start_env(root@, pview(partials@), policy_view(*policy)), SHtml::Data, view_nodes(*nodes))->Ok_0);
            }
            Ok(out)
        }
        Err(e) => Err(Failed { kind: e, at: fr.failure }),
    }
}

/// `render_detailed`, without where an error happened.
pub fn render<'a>(
    root: &'a Vec<(&'a str, Value<'a>)>,
    partials: &Vec<PartialRef<'a>>,
    policy: &Policy,
    nodes: &'a Nodes,
    anns: &'a Vec<Ann>,
) -> (r: Result<String, Error>)
    requires
        partials_ok(policy_view(*policy), partials@),
        ann_list_ok(policy_view(*policy), SHtml::Data, view_nodes(*nodes), anns@, 0),
    ensures
        match r {
            Ok(s) => eval_nodes(start_env(root@, pview(partials@), policy_view(*policy)), SHtml::Data, view_nodes(*nodes))
                == Ok::<Seq<char>, Error>(s@),
            Err(e) => eval_nodes(start_env(root@, pview(partials@), policy_view(*policy)), SHtml::Data, view_nodes(*nodes))
                == Err::<Seq<char>, Error>(e),
        },
{
    match render_detailed(root, partials, policy, nodes, anns) {
        Ok(s) => Ok(s),
        Err(f) => Err(f.kind),
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn s(x: &str) -> String {
        x.to_string()
    }
    fn path(p: &[&str]) -> Vec<String> {
        p.iter().map(|x| x.to_string()).collect()
    }
    fn list(nodes: Vec<Node>) -> Nodes {
        nodes
            .into_iter()
            .rev()
            .fold(Nodes::Nil, |tail, n| Nodes::Cons(Box::new(n), Box::new(tail)))
    }
    fn run<'a>(root: &'a Vec<(&'a str, Value<'a>)>, partials: &Vec<PartialRef<'a>>, t: &'a Nodes) -> Result<String, Error> {
        let p = Policy::default();
        let anns = Box::leak(Box::new(analyze_list(&p, Html::Data, t).expect("analysis").1));
        render(root, partials, &p, t, anns)
    }
    fn root<'a>() -> Vec<(&'a str, Value<'a>)> {
        vec![
            ("name", Value::Str("<A&B>")),
            ("n", Value::Int(-42)),
            ("items", Value::Arr(vec![Value::Int(1), Value::Str("x'y")])),
            ("user", Value::Obj(vec![("id", Value::Int(7))])),
        ]
    }

    #[test]
    fn escapes_variables_and_prints_integers() {
        let t = list(vec![
            Node::Text(s("<p>")),
            Node::Var(path(&["name"]), Modifier::None),
            Node::Text(s(" ")),
            Node::Var(path(&["n"]), Modifier::None),
            Node::Var(path(&["user", "id"]), Modifier::None),
        ]);
        assert_eq!(run(&root(), &Vec::new(), &t).ok().as_deref(), Some("<p>&lt;A&amp;B&gt; -427"));
    }

    #[test]
    fn each_binds_and_shadowing_is_an_error() {
        let ok = list(vec![Node::Each(
            path(&["items"]),
            s("it"),
            Box::new(list(vec![
                Node::Var(path(&["it"]), Modifier::None),
                Node::Text(s(",")),
            ])),
        )]);
        assert_eq!(run(&root(), &Vec::new(), &ok).ok().as_deref(), Some("1,x&#39;y,"));
        let shadow = list(vec![Node::Each(
            path(&["items"]),
            s("name"),
            Box::new(list(vec![])),
        )]);
        assert!(matches!(run(&root(), &Vec::new(), &shadow), Err(Error::Shadowing)));
    }

    #[test]
    fn an_include_that_binds_a_name_twice_is_a_syntax_error() {
        // The parser refuses it; a tree built by hand is refused the same way,
        // before the partial is looked for.
        let t = list(vec![Node::Include(
            s("/p"),
            vec![(s("x"), path(&["name"])), (s("x"), path(&["n"]))],
        )]);
        let partials = vec![("/p", None)];
        assert!(matches!(run(&root(), &partials, &t), Err(Error::Parse)));
        // With distinct names it is the partial that is missing.
        let t = list(vec![Node::Include(s("/p"), vec![(s("x"), path(&["name"])), (s("y"), path(&["n"]))])]);
        assert!(matches!(run(&root(), &Vec::new(), &t), Err(Error::Include)));
    }

    #[test]
    fn errors() {
        let undefined = list(vec![Node::Var(path(&["nope"]), Modifier::None)]);
        assert!(matches!(run(&root(), &Vec::new(), &undefined), Err(Error::UndefinedVariable)));
        let into_int = list(vec![Node::Var(path(&["n", "x"]), Modifier::None)]);
        assert!(matches!(run(&root(), &Vec::new(), &into_int), Err(Error::Type)));
        let arr = list(vec![Node::Var(path(&["items"]), Modifier::None)]);
        assert!(matches!(run(&root(), &Vec::new(), &arr), Err(Error::Type)));
        let unsecure = list(vec![Node::Unsecure(path(&["name"]))]);
        assert_eq!(run(&root(), &Vec::new(), &unsecure).ok().as_deref(), Some("<A&B>"));
    }
}
