//! Evaluation: the specification (a port of `Spec/Prim.lean` and
//! `Spec/Eval.lean` as functions, since evaluation is deterministic)
//! and the executable renderer, proved equal to it.
//!
//! What is not here yet: `include` (needs the parser's `Loads`), and
//! the data check (spec 3.2) that turns a JSON number which is not an
//! integer into a type error before rendering.

use crate::text::*;
use crate::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

// ---------------------------------------------------------------- spec

/// `Env`: the root object, and the local bindings, innermost last.
pub ghost struct Env {
    pub root: Seq<(String, Value)>,
    pub scopes: Seq<(Seq<char>, Value)>,
}

/// `Find`: the first binding with this key.
pub open spec fn find_from(kvs: Seq<(String, Value)>, k: Seq<char>, i: int) -> Option<Value>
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

pub open spec fn find(kvs: Seq<(String, Value)>, k: Seq<char>) -> Option<Value> {
    find_from(kvs, k, 0)
}

/// The last binding with this key at an index <= i (the innermost).
pub open spec fn find_last(kvs: Seq<(Seq<char>, Value)>, k: Seq<char>, i: int) -> Option<Value>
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
pub open spec fn lookup(env: Env, k: Seq<char>) -> Option<Value> {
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
pub open spec fn walk(v: Value, path: Seq<Seq<char>>, i: int) -> Result<Value, Error>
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
pub open spec fn resolve(env: Env, path: Seq<Seq<char>>) -> Result<Value, Error> {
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

/// `Eval` for one node.
pub open spec fn eval_node(env: Env, n: SNode) -> Result<Seq<char>, Error>
    decreases n, 2int,
{
    match n {
        SNode::Text(s) => Ok(s),
        SNode::Var(p, m) => match resolve(env, p) {
            Err(e) => Err(e),
            Ok(v) => match stringify(m, v) {
                Err(e) => Err(e),
                Ok(s) => Ok(escape_seq(s)),
            },
        },
        SNode::Unsecure(p) => match resolve(env, p) {
            Err(e) => Err(e),
            Ok(v) => plain(v),
        },
        SNode::If(p, t, e) => match resolve(env, p) {
            Err(er) => Err(er),
            Ok(v) => if truthy(v) {
                eval_nodes(env, *t)
            } else {
                match e {
                    Some(b) => eval_nodes(env, *b),
                    None => Ok(Seq::empty()),
                }
            },
        },
        SNode::Unless(p, b) => match resolve(env, p) {
            Err(er) => Err(er),
            Ok(v) => if truthy(v) { Ok(Seq::empty()) } else { eval_nodes(env, *b) },
        },
        SNode::Each(p, name, b) => match resolve(env, p) {
            Err(er) => Err(er),
            Ok(Value::Arr(xs)) => eval_each(env, name, *b, xs@, 0, Seq::empty()),
            Ok(_) => Err(Error::Type),
        },
    }
}

/// `Eval` for a list of nodes: left to right, stopping at the first error.
pub open spec fn eval_nodes(env: Env, ns: SNodes) -> Result<Seq<char>, Error>
    decreases ns, 0int,
{
    match ns {
        SNodes::Nil => Ok(Seq::empty()),
        SNodes::Cons(h, t) => match eval_node(env, *h) {
            Err(e) => Err(e),
            Ok(a) => match eval_nodes(env, *t) {
                Err(e) => Err(e),
                Ok(b) => Ok(a + b),
            },
        },
    }
}

/// `Eval` for the iterations of `each` from item `i`, with the output
/// of the earlier iterations in `acc`. A name that is already visible
/// is a shadowing error before the body (`each_shadow`).
pub open spec fn eval_each(
    env: Env,
    name: Seq<char>,
    body: SNodes,
    items: Seq<Value>,
    i: int,
    acc: Seq<char>,
) -> Result<Seq<char>, Error>
    decreases body, items.len() - i,
{
    if i < 0 || i >= items.len() {
        Ok(acc)
    } else if binds(env, name) {
        Err(Error::Shadowing)
    } else {
        let inner = Env { root: env.root, scopes: env.scopes.push((name, items[i])) };
        match eval_nodes(inner, body) {
            Err(e) => Err(e),
            Ok(a) => eval_each(env, name, body, items, i + 1, acc + a),
        }
    }
}

// ---------------------------------------------------------------- exec

/// The spec view of the executable scope stack (references are read through).
pub open spec fn ds(scopes: Seq<(&String, &Value)>) -> Seq<(Seq<char>, Value)> {
    Seq::new(scopes.len(), |i: int| (scopes[i].0@, *scopes[i].1))
}

/// First binding with this key.
pub fn find_exec<'a>(kvs: &'a Vec<(String, Value)>, k: &str) -> (r: Option<&'a Value>)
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
        if kvs[i].0.as_str() == k {
            return Some(&kvs[i].1);
        }
        i += 1;
    }
    None
}

/// `lookup`, over the executable state.
pub fn lookup_exec<'a>(
    root: &'a Vec<(String, Value)>,
    scopes: &Vec<(&'a String, &'a Value)>,
    k: &str,
) -> (r: Option<&'a Value>)
    ensures
        match r {
            Some(v) => lookup(Env { root: root@, scopes: ds(scopes@) }, k@) == Some(*v),
            None => lookup(Env { root: root@, scopes: ds(scopes@) }, k@) is None,
        },
{
    let mut i = scopes.len();
    while i > 0
        invariant
            0 <= i <= scopes@.len(),
            find_last(ds(scopes@), k@, scopes@.len() - 1) == find_last(ds(scopes@), k@, i as int - 1),
        decreases i,
    {
        i -= 1;
        if scopes[i].0.as_str() == k {
            return Some(scopes[i].1);
        }
    }
    find_exec(root, k)
}

/// `binds`, over the executable state.
pub fn binds_exec<'a>(
    root: &'a Vec<(String, Value)>,
    scopes: &Vec<(&'a String, &'a Value)>,
    name: &str,
) -> (r: bool)
    ensures r == binds(Env { root: root@, scopes: ds(scopes@) }, name@),
{
    if let Some(_) = find_exec(root, name) {
        return true;
    }
    let mut i = 0;
    while i < scopes.len()
        invariant
            0 <= i <= scopes@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] ds(scopes@)[j]).0 != name@,
        decreases scopes@.len() - i,
    {
        if scopes[i].0.as_str() == name {
            assert(ds(scopes@).len() == scopes@.len());
            assert(ds(scopes@)[i as int].0 == name@);
            let ghost env = Env { root: root@, scopes: ds(scopes@) };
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
pub fn walk_exec<'a>(v: &'a Value, path: &Vec<String>, i: usize) -> (r: Result<&'a Value, Error>)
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
    root: &'a Vec<(String, Value)>,
    scopes: &Vec<(&'a String, &'a Value)>,
    path: &Vec<String>,
) -> (r: Result<&'a Value, Error>)
    ensures
        match r {
            Ok(w) => resolve(Env { root: root@, scopes: ds(scopes@) }, view_path(path@)) == Ok::<Value, Error>(*w),
            Err(e) => resolve(Env { root: root@, scopes: ds(scopes@) }, view_path(path@)) == Err::<Value, Error>(e),
        },
{
    if path.len() == 0 {
        return Err(Error::UndefinedVariable);
    }
    match lookup_exec(root, scopes, path[0].as_str()) {
        None => Err(Error::UndefinedVariable),
        Some(v) => walk_exec(v, path, 1),
    }
}

/// Escaping leaves a decimal integer unchanged: it has no special characters.
pub proof fn escape_dec_nat(n: nat)
    ensures escape_seq(dec_nat(n)) == dec_nat(n),
    decreases n,
{
    if n < 10 {
        reveal_with_fuel(dec_nat, 2);
        reveal_with_fuel(escape_seq, 2);
        assert(dec_nat(n) =~= seq![digit_char(n as int)]);
        assert(escape_seq(dec_nat(n)) =~= dec_nat(n));
    } else {
        escape_dec_nat((n / 10) as nat);
        reveal_with_fuel(dec_nat, 2);
        let d = digit_char((n % 10) as int);
        escape_seq_push(dec_nat((n / 10) as nat), d);
        assert(escape_char_seq(d) =~= seq![d]);
    }
}

pub proof fn escape_dec_int(i: int)
    ensures escape_seq(dec_int(i)) == dec_int(i),
{
    if i >= 0 {
        escape_dec_nat(i as nat);
    } else {
        escape_dec_nat((-i) as nat);
        // The result starts with `-`, which is not special; escape distributes over `+`.
        let tail = dec_nat((-i) as nat);
        reveal_with_fuel(escape_seq, 2);
        assert((seq!['-'] + tail).subrange(1, (seq!['-'] + tail).len() as int) =~= tail);
        assert(escape_seq(seq!['-'] + tail) =~= seq!['-'] + escape_seq(tail));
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
    }
}

/// What it means for an executable result to agree with the spec result.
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

/// Render one node, appending to `out`. On `Err`, `out` is unspecified.
pub fn eval_node_exec<'a>(
    root: &'a Vec<(String, Value)>,
    scopes: &mut Vec<(&'a String, &'a Value)>,
    n: &'a Node,
    out: &mut String,
) -> (r: Result<(), Error>)
    ensures
        final(scopes)@ == old(scopes)@,
        agrees(
            eval_node(Env { root: root@, scopes: ds(old(scopes)@) }, view_node(*n)),
            r,
            old(out)@,
            final(out)@,
        ),
    decreases *n, 2int,
{
    match n {
        Node::Text(s) => {
            out.push_str(s.as_str());
            Ok(())
        }
        Node::Var(p, m) => {
            let v = match resolve_exec(root, scopes, p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            match v {
                Value::Str(s) => {
                    if matches!(*m, Modifier::Required) && s.is_empty() {
                        return Err(Error::Type);
                    }
                    escape_into(out, s.as_str());
                    Ok(())
                }
                Value::Int(i) => {
                    push_dec_int(out, *i);
                    proof { escape_dec_int(*i as int); }
                    Ok(())
                }
                Value::Null => {
                    if matches!(*m, Modifier::Nullable) { Ok(()) } else { Err(Error::Type) }
                }
                _ => Err(Error::Type),
            }
        }
        Node::Unsecure(p) => {
            let v = match resolve_exec(root, scopes, p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            match v {
                Value::Str(s) => {
                    out.push_str(s.as_str());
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
            let v = match resolve_exec(root, scopes, p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if truthy_exec(v) {
                eval_nodes_exec(root, scopes, &**t, out)
            } else {
                match e {
                    Some(b) => eval_nodes_exec(root, scopes, &**b, out),
                    None => Ok(()),
                }
            }
        }
        Node::Unless(p, b) => {
            let v = match resolve_exec(root, scopes, p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if truthy_exec(v) { Ok(()) } else { eval_nodes_exec(root, scopes, &**b, out) }
        }
        Node::Each(p, name, b) => {
            let v = match resolve_exec(root, scopes, p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            match v {
                Value::Arr(xs) => eval_each_exec(root, scopes, name, &**b, xs, out),
                _ => Err(Error::Type),
            }
        }
    }
}

/// Render a list of nodes.
pub fn eval_nodes_exec<'a>(
    root: &'a Vec<(String, Value)>,
    scopes: &mut Vec<(&'a String, &'a Value)>,
    ns: &'a Nodes,
    out: &mut String,
) -> (r: Result<(), Error>)
    ensures
        final(scopes)@ == old(scopes)@,
        agrees(
            eval_nodes(Env { root: root@, scopes: ds(old(scopes)@) }, view_nodes(*ns)),
            r,
            old(out)@,
            final(out)@,
        ),
    decreases *ns, 0int,
{
    match ns {
        Nodes::Nil => Ok(()),
        Nodes::Cons(h, t) => {
            let ghost mid;
            match eval_node_exec(root, scopes, &**h, out) {
                Err(e) => Err(e),
                Ok(()) => {
                    proof { mid = out@; }
                    let r = eval_nodes_exec(root, scopes, &**t, out);
                    proof {
                        if r is Ok {
                            let env = Env { root: root@, scopes: ds(old(scopes)@) };
                            let a = eval_node(env, view_node(**h))->Ok_0;
                            let b = eval_nodes(env, view_nodes(**t))->Ok_0;
                            assert(mid =~= old(out)@ + a);
                            assert(out@ =~= mid + b);
                            assert(out@ =~= old(out)@ + (a + b));
                        }
                    }
                    r
                }
            }
        }
    }
}

/// The iterations of `each`.
pub fn eval_each_exec<'a>(
    root: &'a Vec<(String, Value)>,
    scopes: &mut Vec<(&'a String, &'a Value)>,
    name: &'a String,
    body: &'a Nodes,
    items: &'a Vec<Value>,
    out: &mut String,
) -> (r: Result<(), Error>)
    ensures
        final(scopes)@ == old(scopes)@,
        agrees(
            eval_each(Env { root: root@, scopes: ds(old(scopes)@) }, name@, view_nodes(*body), items@, 0, Seq::empty()),
            r,
            old(out)@,
            final(out)@,
        ),
    decreases *body, 1int,
{
    let ghost env = Env { root: root@, scopes: ds(scopes@) };
    let ghost start = eval_each(env, name@, view_nodes(*body), items@, 0, Seq::<char>::empty());
    let ghost old_out = out@;
    let ghost mut acc: Seq<char> = Seq::empty();
    let mut i = 0;
    while i < items.len()
        invariant
            0 <= i <= items@.len(),
            scopes@ == old(scopes)@,
            env == (Env { root: root@, scopes: ds(old(scopes)@) }),
            out@ == old_out + acc,
            eval_each(env, name@, view_nodes(*body), items@, i as int, acc) == start,
            start == eval_each(Env { root: root@, scopes: ds(old(scopes)@) }, name@, view_nodes(*body), items@, 0, Seq::<char>::empty()),
        decreases items@.len() - i,
    {
        if binds_exec(root, scopes, name.as_str()) {
            return Err(Error::Shadowing);
        }
        scopes.push((name, &items[i]));
        proof {
            assert(ds(scopes@) =~= ds(old(scopes)@).push((name@, items@[i as int])));
        }
        let ghost before = out@;
        let r = eval_nodes_exec(root, scopes, body, out);
        scopes.pop();
        proof {
            assert(scopes@ =~= old(scopes)@);
        }
        match r {
            Err(e) => {
                proof {
                    let inner = Env { root: env.root, scopes: env.scopes.push((name@, items@[i as int])) };
                    assert(eval_nodes(inner, view_nodes(*body)) == Err::<Seq<char>, Error>(e));
                    assert(!binds(env, name@));
                    reveal_with_fuel(eval_each, 2);
                    assert(eval_each(env, name@, view_nodes(*body), items@, i as int, acc) == Err::<Seq<char>, Error>(e));
                    assert(start == Err::<Seq<char>, Error>(e));
                    assert(env == (Env { root: root@, scopes: ds(old(scopes)@) }));
                    assert(start == eval_each(Env { root: root@, scopes: ds(old(scopes)@) }, name@, view_nodes(*body), items@, 0, Seq::<char>::empty()));
                }
                return Err(e);
            }
            Ok(()) => {}
        }
        proof {
            let inner = Env { root: env.root, scopes: env.scopes.push((name@, items@[i as int])) };
            let a = out@.subrange(before.len() as int, out@.len() as int);
            assert(eval_nodes(inner, view_nodes(*body)) is Ok);
            assert(out@ =~= before + a);
            assert(a == eval_nodes(inner, view_nodes(*body))->Ok_0);
            assert(out@ =~= old_out + (acc + a));
            acc = acc + a;
        }
        i += 1;
    }
    Ok(())
}

/// Render `nodes` against the root object `root`.
///
/// The result is the string the specification (`eval_nodes`) gives,
/// or the error it gives.
pub fn render(root: &Vec<(String, Value)>, nodes: &Nodes) -> (r: Result<String, Error>)
    ensures
        match r {
            Ok(s) => eval_nodes(Env { root: root@, scopes: Seq::empty() }, view_nodes(*nodes))
                == Ok::<Seq<char>, Error>(s@),
            Err(e) => eval_nodes(Env { root: root@, scopes: Seq::empty() }, view_nodes(*nodes))
                == Err::<Seq<char>, Error>(e),
        },
{
    let mut scopes: Vec<(&String, &Value)> = Vec::new();
    let mut out = String::new();
    proof {
        assert(ds(scopes@) =~= Seq::<(Seq<char>, Value)>::empty());
    }
    match eval_nodes_exec(root, &mut scopes, nodes, &mut out) {
        Ok(()) => {
            proof {
                assert(out@ =~= Seq::<char>::empty() + eval_nodes(Env { root: root@, scopes: Seq::empty() }, view_nodes(*nodes))->Ok_0);
            }
            Ok(out)
        }
        Err(e) => Err(e),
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
    fn root() -> Vec<(String, Value)> {
        vec![
            (s("name"), Value::Str(s("<A&B>"))),
            (s("n"), Value::Int(-42)),
            (s("items"), Value::Arr(vec![Value::Int(1), Value::Str(s("x'y"))])),
            (s("user"), Value::Obj(vec![(s("id"), Value::Int(7))])),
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
        assert_eq!(render(&root(), &t).ok().as_deref(), Some("<p>&lt;A&amp;B&gt; -427"));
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
        assert_eq!(render(&root(), &ok).ok().as_deref(), Some("1,x&#39;y,"));
        let shadow = list(vec![Node::Each(
            path(&["items"]),
            s("name"),
            Box::new(list(vec![])),
        )]);
        assert!(matches!(render(&root(), &shadow), Err(Error::Shadowing)));
    }

    #[test]
    fn errors() {
        let undefined = list(vec![Node::Var(path(&["nope"]), Modifier::None)]);
        assert!(matches!(render(&root(), &undefined), Err(Error::UndefinedVariable)));
        let into_int = list(vec![Node::Var(path(&["n", "x"]), Modifier::None)]);
        assert!(matches!(render(&root(), &into_int), Err(Error::Type)));
        let arr = list(vec![Node::Var(path(&["items"]), Modifier::None)]);
        assert!(matches!(render(&root(), &arr), Err(Error::Type)));
        let unsecure = list(vec![Node::Unsecure(path(&["name"]))]);
        assert_eq!(render(&root(), &unsecure).ok().as_deref(), Some("<A&B>"));
    }
}
