//! Evaluation: the specification (a port of `Spec/Prim.lean` and
//! `Spec/Eval.lean` as functions, since evaluation is deterministic)
//! and the executable renderer, proved equal to it.
//!
//! What is not here yet: `include` (needs the parser's `Loads`), and
//! the data check (spec 3.2) that turns a JSON number which is not an
//! integer into a type error before rendering.

#[cfg(verus_only)]
use crate::tag::keys_distinct;
use crate::text::*;
use crate::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

// ---------------------------------------------------------------- spec

/// `Env`: the root object, and the local bindings, innermost last.
pub ghost struct Env<'a> {
    pub root: Seq<(&'a str, Value<'a>)>,
    pub scopes: Seq<(Seq<char>, Value<'a>)>,
    /// The partials: name and parsed body (`None` if the source does not
    /// parse), the first match wins.
    pub partials: Seq<(Seq<char>, Option<SNodes>)>,
    /// The `include`s being evaluated, outermost first.
    pub stack: Seq<Seq<char>>,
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

/// `Eval` for one node.
pub open spec fn eval_node(env: Env, n: SNode) -> Result<Seq<char>, Error>
    decreases remaining(env.partials, env.stack), n, 2int,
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
                Some(Some(body)) => match eval_args(env, args, 0) {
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
                            body,
                        )
                    },
                },
            }
        },
    }
}

/// `Eval` for a list of nodes: left to right, stopping at the first error.
pub open spec fn eval_nodes(env: Env, ns: SNodes) -> Result<Seq<char>, Error>
    decreases remaining(env.partials, env.stack), ns, 0int,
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
pub open spec fn eval_each<'a>(
    env: Env,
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
        match eval_nodes(inner, body) {
            Err(e) => Err(e),
            Ok(a) => eval_each(env, name, body, items, i + 1, acc + a),
        }
    }
}

/// `eval_nodes`, with the output of the nodes before `ns` in `acc`: the
/// executable code goes along the list node by node (a long list must not use
/// a stack frame for each node), and this is the state it is in.
pub open spec fn eval_nodes_from(env: Env, ns: SNodes, acc: Seq<char>) -> Result<Seq<char>, Error>
    decreases ns,
{
    match ns {
        SNodes::Nil => Ok(acc),
        SNodes::Cons(h, t) => match eval_node(env, *h) {
            Err(e) => Err(e),
            Ok(a) => eval_nodes_from(env, *t, acc + a),
        },
    }
}

/// Going along the list with the output so far gives what `eval_nodes` gives,
/// after that output.
pub proof fn lemma_eval_nodes_from(env: Env, ns: SNodes, acc: Seq<char>)
    ensures
        eval_nodes_from(env, ns, acc) == match eval_nodes(env, ns) {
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
            if let Ok(a) = eval_node(env, *h) {
                lemma_eval_nodes_from(env, *t, acc + a);
                if let Ok(b) = eval_nodes(env, *t) {
                    assert(acc + (a + b) =~= acc + a + b);
                }
            }
        }
    }
}

// ---------------------------------------------------------------- exec

/// The spec view of the executable scope stack (references are read through).
pub open spec fn ds<'a>(scopes: Seq<(String, &'a Value<'a>)>) -> Seq<(Seq<char>, Value<'a>)> {
    Seq::new(scopes.len(), |i: int| (scopes[i].0@, *scopes[i].1))
}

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
    scopes: &Vec<(String, &'a Value<'a>)>,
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
        if scopes[i].0.as_str() == k {
            return Some(scopes[i].1);
        }
    }
    find_exec(root, k)
}

/// `binds`, over the executable state.
pub fn binds_exec<'a>(
    Ghost(env): Ghost<Env>,
    root: &'a Vec<(&'a str, Value<'a>)>,
    scopes: &Vec<(String, &'a Value<'a>)>,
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
        if scopes[i].0.as_str() == name {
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
    scopes: &Vec<(String, &'a Value<'a>)>,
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
        Value::Float => true,
    }
}

/// The parsed partials the executable code holds, as the spec sees them.
pub open spec fn pview(ps: Seq<(String, Option<&Nodes>)>) -> Seq<(Seq<char>, Option<SNodes>)> {
    Seq::new(ps.len(), |k: int| (ps[k].0@, match ps[k].1 {
        Some(n) => Some(view_nodes(*n)),
        None => None,
    }))
}

pub open spec fn sview(st: Seq<String>) -> Seq<Seq<char>> {
    Seq::new(st.len(), |k: int| st[k]@)
}

/// The specification's environment for the executable state.
pub open spec fn env_of<'a>(
    root: Seq<(&'a str, Value<'a>)>,
    partials: Seq<(String, Option<&Nodes>)>,
    scopes: Seq<(String, &'a Value<'a>)>,
    stack: Seq<String>,
) -> Env<'a> {
    Env { root, scopes: ds(scopes), partials: pview(partials), stack: sview(stack) }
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

/// A copy of a string.
pub fn clone_string(s: &String) -> (r: String)
    ensures r@ == s@,
{
    crate::block::string_of_vec(&crate::parse::chars_of(s.as_str()))
}

pub fn stack_contains(stack: &Vec<String>, name: &String) -> (r: bool)
    ensures r == sview(stack@).contains(name@),
{
    let mut k = 0;
    while k < stack.len()
        invariant
            k <= stack@.len(),
            forall|m: int| 0 <= m < k ==> sview(stack@)[m] != name@,
        decreases stack@.len() - k,
    {
        if stack[k].as_str() == name.as_str() {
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

/// The first partial with this name: its parsed body, or `None` if it does not parse.
pub fn find_partial_exec<'p>(partials: &Vec<(String, Option<&'p Nodes>)>, name: &String)
    -> (r: Option<Option<&'p Nodes>>)
    ensures
        match r {
            Some(p) => find_partial(pview(partials@), name@) == Some(match p {
                Some(n) => Some(view_nodes(*n)),
                None => None,
            }),
            None => find_partial(pview(partials@), name@) is None,
        },
{
    let mut k = 0;
    while k < partials.len()
        invariant
            k <= partials@.len(),
            find_partial(pview(partials@), name@) == find_partial_from(pview(partials@), name@, k as int),
        decreases partials@.len() - k,
    {
        if partials[k].0.as_str() == name.as_str() {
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
    scopes: &Vec<(String, &'a Value<'a>)>,
    args: &Vec<(String, Vec<String>)>,
) -> (r: Result<Vec<(String, &'a Value<'a>)>, Error>)
    requires env.root == root@, env.scopes == ds(scopes@),
    ensures
        match r {
            Ok(b) => eval_args(env, view_args(args@), 0) == Ok::<Seq<(Seq<char>, Value<'a>)>, Error>(ds(b@)),
            Err(e) => eval_args(env, view_args(args@), 0) == Err::<Seq<(Seq<char>, Value<'a>)>, Error>(e),
        },
{
    let ghost av = view_args(args@);
    let mut bound: Vec<(String, &'a Value<'a>)> = Vec::new();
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
                let name = clone_string(&args[i].0);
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



/// Render one node, appending to `out`. On `Err`, `out` is unspecified.
pub fn eval_node_exec<'a>(
    root: &'a Vec<(&'a str, Value<'a>)>,
    partials: &Vec<(String, Option<&Nodes>)>,
    scopes: &mut Vec<(String, &'a Value<'a>)>,
    stack: &mut Vec<String>,
    n: &Node,
    out: &mut String,
) -> (r: Result<(), Error>)
    ensures
        final(scopes)@ == old(scopes)@,
        final(stack)@ == old(stack)@,
        agrees(
            eval_node(env_of(root@, partials@, old(scopes)@, old(stack)@), view_node(*n)),
            r,
            old(out)@,
            final(out)@,
        ),
    decreases remaining(pview(partials@), sview(stack@)), *n, 2int,
{
    match n {
        Node::Text(s) => {
            out.push_str(s.as_str());
            Ok(())
        }
        Node::Var(p, m) => {
            let v = match resolve_exec(Ghost(env_of(root@, partials@, scopes@, stack@)), root, scopes, p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            match v {
                Value::Str(s) => {
                    if matches!(*m, Modifier::Required) && s.is_empty() {
                        return Err(Error::Type);
                    }
                    escape_into(out, s);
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
            let v = match resolve_exec(Ghost(env_of(root@, partials@, scopes@, stack@)), root, scopes, p) {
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
            let v = match resolve_exec(Ghost(env_of(root@, partials@, scopes@, stack@)), root, scopes, p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if truthy_exec(v) {
                eval_nodes_exec(root, partials, scopes, stack, &**t, out)
            } else {
                match e {
                    Some(b) => eval_nodes_exec(root, partials, scopes, stack, &**b, out),
                    None => Ok(()),
                }
            }
        }
        Node::Unless(p, b) => {
            let v = match resolve_exec(Ghost(env_of(root@, partials@, scopes@, stack@)), root, scopes, p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if truthy_exec(v) { Ok(()) } else { eval_nodes_exec(root, partials, scopes, stack, &**b, out) }
        }
        Node::Each(p, name, b) => {
            let v = match resolve_exec(Ghost(env_of(root@, partials@, scopes@, stack@)), root, scopes, p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            match v {
                Value::Arr(xs) => eval_each_exec(root, partials, scopes, stack, name, &**b, xs, out),
                _ => Err(Error::Type),
            }
        }
        Node::Include(_, _) => eval_include_exec(root, partials, scopes, stack, n, out),
    }
}


/// Render a list of nodes, one node after the other.
pub fn eval_nodes_exec<'a>(
    root: &'a Vec<(&'a str, Value<'a>)>,
    partials: &Vec<(String, Option<&Nodes>)>,
    scopes: &mut Vec<(String, &'a Value<'a>)>,
    stack: &mut Vec<String>,
    ns: &Nodes,
    out: &mut String,
) -> (r: Result<(), Error>)
    ensures
        final(scopes)@ == old(scopes)@,
        final(stack)@ == old(stack)@,
        agrees(
            eval_nodes(env_of(root@, partials@, old(scopes)@, old(stack)@), view_nodes(*ns)),
            r,
            old(out)@,
            final(out)@,
        ),
    decreases remaining(pview(partials@), sview(stack@)), *ns, 0int,
{
    let ghost env = env_of(root@, partials@, scopes@, stack@);
    let ghost start = eval_nodes_from(env, view_nodes(*ns), Seq::<char>::empty());
    let ghost old_out = out@;
    let ghost mut acc: Seq<char> = Seq::empty();
    proof { lemma_eval_nodes_from(env, view_nodes(*ns), Seq::empty()); }
    let mut cur: &Nodes = ns;
    loop
        invariant
            scopes@ == old(scopes)@,
            stack@ == old(stack)@,
            env == env_of(root@, partials@, old(scopes)@, old(stack)@),
            old_out == old(out)@,
            out@ == old_out + acc,
            *cur == *ns || decreases_to!(*ns => *cur),
            eval_nodes_from(env, view_nodes(*cur), acc) == start,
            start == eval_nodes_from(
                env_of(root@, partials@, old(scopes)@, old(stack)@),
                view_nodes(*ns),
                Seq::<char>::empty(),
            ),
            start == match eval_nodes(env, view_nodes(*ns)) {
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
                    assert(eval_nodes(env, view_nodes(*ns)) is Ok);
                    let b = eval_nodes(env, view_nodes(*ns))->Ok_0;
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
                }
                let ghost before = out@;
                match eval_node_exec(root, partials, scopes, stack, &**h, out) {
                    Err(e) => {
                        proof {
                            assert(eval_node(env, view_node(**h)) == Err::<Seq<char>, Error>(e));
                            assert(start == Err::<Seq<char>, Error>(e));
                        }
                        return Err(e);
                    }
                    Ok(()) => {
                        proof {
                            let a = eval_node(env, view_node(**h))->Ok_0;
                            assert(out@ =~= before + a);
                            assert(out@ =~= old_out + (acc + a));
                            acc = acc + a;
                            assert(decreases_to!(*cur => **t));
                            assert(decreases_to!(*ns => **t));
                        }
                        cur = &**t;
                    }
                }
            }
        }
    }
}

/// The iterations of `each`.
pub fn eval_each_exec<'a>(
    root: &'a Vec<(&'a str, Value<'a>)>,
    partials: &Vec<(String, Option<&Nodes>)>,
    scopes: &mut Vec<(String, &'a Value<'a>)>,
    stack: &mut Vec<String>,
    name: &String,
    body: &Nodes,
    items: &'a Vec<Value<'a>>,
    out: &mut String,
) -> (r: Result<(), Error>)
    ensures
        final(scopes)@ == old(scopes)@,
        final(stack)@ == old(stack)@,
        agrees(
            eval_each(
                env_of(root@, partials@, old(scopes)@, old(stack)@),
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
    decreases remaining(pview(partials@), sview(stack@)), *body, 1int,
{
    let ghost env = env_of(root@, partials@, scopes@, stack@);
    let ghost start = eval_each(env, name@, view_nodes(*body), items@, 0, Seq::<char>::empty());
    let ghost old_out = out@;
    let ghost mut acc: Seq<char> = Seq::empty();
    let mut i = 0;
    while i < items.len()
        invariant
            i <= items@.len(),
            scopes@ == old(scopes)@,
            stack@ == old(stack)@,
            env == env_of(root@, partials@, old(scopes)@, old(stack)@),
            out@ == old_out + acc,
            eval_each(env, name@, view_nodes(*body), items@, i as int, acc) == start,
            start == eval_each(
                env_of(root@, partials@, old(scopes)@, old(stack)@),
                name@,
                view_nodes(*body),
                items@,
                0,
                Seq::<char>::empty(),
            ),
        decreases items@.len() - i,
    {
        proof { reveal_with_fuel(eval_each, 2); }
        if binds_exec(Ghost(env), root, scopes, name.as_str()) {
            return Err(Error::Shadowing);
        }
        scopes.push((clone_string(name), &items[i]));
        proof {
            assert(ds(scopes@) =~= ds(old(scopes)@).push((name@, items@[i as int])));
        }
        let ghost before = out@;
        let r = eval_nodes_exec(root, partials, scopes, stack, body, out);
        scopes.pop();
        proof {
            assert(scopes@ =~= old(scopes)@);
        }
        match r {
            Err(e) => {
                proof {
                    let inner = Env { scopes: env.scopes.push((name@, items@[i as int])), ..env };
                    assert(eval_nodes(inner, view_nodes(*body)) == Err::<Seq<char>, Error>(e));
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

/// The names of the arguments of an `include` are all different.
pub fn args_distinct_exec(args: &Vec<(String, Vec<String>)>) -> (r: bool)
    ensures r == keys_distinct(view_args(args@)),
{
    let mut a = 0;
    while a < args.len()
        invariant
            a <= args@.len(),
            forall|x: int, y: int| 0 <= x < y < args@.len() && x < a
                ==> (#[trigger] args@[x]).0@ != (#[trigger] args@[y]).0@,
        decreases args@.len() - a,
    {
        let mut b = a + 1;
        while b < args.len()
            invariant
                a < args@.len(),
                a + 1 <= b <= args@.len(),
                forall|x: int, y: int| 0 <= x < y < args@.len() && x < a
                    ==> (#[trigger] args@[x]).0@ != (#[trigger] args@[y]).0@,
                forall|y: int| a < y < b ==> args@[a as int].0@ != (#[trigger] args@[y]).0@,
            decreases args@.len() - b,
        {
            if args[a].0.as_str() == args[b].0.as_str() {
                proof {
                    let av = view_args(args@);
                    assert(av[a as int].0 == av[b as int].0);
                    assert(!keys_distinct(av));
                }
                return false;
            }
            b += 1;
        }
        a += 1;
    }
    proof {
        let av = view_args(args@);
        assert(forall|x: int, y: int| 0 <= x < y < av.len() ==> (#[trigger] av[x]).0 != (#[trigger] av[y]).0);
    }
    true
}

/// `include`: the partial is read, its arguments are bound in a new scope,
/// and its body is rendered with the partial's name on the stack.
pub fn eval_include_exec<'a>(
    root: &'a Vec<(&'a str, Value<'a>)>,
    partials: &Vec<(String, Option<&Nodes>)>,
    scopes: &mut Vec<(String, &'a Value<'a>)>,
    stack: &mut Vec<String>,
    n: &Node,
    out: &mut String,
) -> (r: Result<(), Error>)
    requires n is Include,
    ensures
        final(scopes)@ == old(scopes)@,
        final(stack)@ == old(stack)@,
        agrees(
            eval_node(env_of(root@, partials@, old(scopes)@, old(stack)@), view_node(*n)),
            r,
            old(out)@,
            final(out)@,
        ),
    decreases remaining(pview(partials@), sview(stack@)), *n, 1int,
{
    let (name, args) = match n {
        Node::Include(name, args) => (name, args),
        _ => return Err(Error::Include),
    };
    let ghost env = env_of(root@, partials@, scopes@, stack@);
    if !args_distinct_exec(args) {
        return Err(Error::Parse);
    }
    if stack_contains(stack, name) {
        return Err(Error::Include);
    }
    let found = match find_partial_exec(partials, name) {
        Some(p) => p,
        None => return Err(Error::Include),
    };
    let body: &Nodes = match found {
        Some(b) => b,
        None => return Err(Error::Parse),
    };
    let bound = match resolve_args_exec(Ghost(env), root, scopes, args) {
        Ok(b) => b,
        Err(e) => return Err(e),
    };
    let base = scopes.len();
    let mut bound = bound;
    let ghost bound_view = ds(bound@);
    scopes.append(&mut bound);
    stack.push(clone_string(name));
    proof {
        assert(ds(scopes@) =~= ds(old(scopes)@) + bound_view);
        assert(sview(stack@) =~= sview(old(stack)@).push(name@));
        // The partial is listed and not on the stack, so `remaining` goes down.
        lemma_find_partial_name(pview(partials@), name@, 0);
        lemma_remaining_lt(pview(partials@), sview(old(stack)@), name@, 0);
    }
    let ghost before = out@;
    let r = eval_nodes_exec(root, partials, scopes, stack, body, out);
    stack.pop();
    let mut k = scopes.len();
    while k > base
        invariant
            base <= k <= scopes@.len(),
            scopes@.len() == k,
            base == old(scopes)@.len(),
            scopes@ == old(scopes)@ + scopes@.subrange(base as int, k as int),
        decreases k,
    {
        scopes.pop();
        k -= 1;
    }
    proof {
        assert(scopes@ =~= old(scopes)@);
        assert(stack@ =~= old(stack)@);
    }
    r
}


/// Render `nodes` against the root object `root`, with these partials.
///
/// The result is the string the specification (`eval_nodes`) gives,
/// or the error it gives.
pub fn render<'a>(
    root: &'a Vec<(&'a str, Value<'a>)>,
    partials: &Vec<(String, Option<&Nodes>)>,
    nodes: &Nodes,
) -> (r: Result<String, Error>)
    ensures
        match r {
            Ok(s) => eval_nodes(start_env(root@, pview(partials@)), view_nodes(*nodes))
                == Ok::<Seq<char>, Error>(s@),
            Err(e) => eval_nodes(start_env(root@, pview(partials@)), view_nodes(*nodes))
                == Err::<Seq<char>, Error>(e),
        },
{
    let mut scopes: Vec<(String, &'a Value<'a>)> = Vec::new();
    let mut stack: Vec<String> = Vec::new();
    let mut out = String::new();
    proof {
        assert(ds(scopes@) =~= Seq::<(Seq<char>, Value<'a>)>::empty());
        assert(sview(stack@) =~= Seq::<Seq<char>>::empty());
        assert(env_of(root@, partials@, scopes@, stack@) == start_env(root@, pview(partials@)));
    }
    match eval_nodes_exec(root, partials, &mut scopes, &mut stack, nodes, &mut out) {
        Ok(()) => {
            proof {
                assert(out@ =~= Seq::<char>::empty() + eval_nodes(start_env(root@, pview(partials@)), view_nodes(*nodes))->Ok_0);
            }
            Ok(out)
        }
        Err(e) => Err(e),
    }
}

/// The environment a render starts in: no locals, nothing included yet.
pub open spec fn start_env<'a>(root: Seq<(&'a str, Value<'a>)>, partials: Seq<(Seq<char>, Option<SNodes>)>) -> Env<'a> {
    Env { root, scopes: Seq::empty(), partials, stack: Seq::empty() }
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
        assert_eq!(render(&root(), &Vec::new(), &t).ok().as_deref(), Some("<p>&lt;A&amp;B&gt; -427"));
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
        assert_eq!(render(&root(), &Vec::new(), &ok).ok().as_deref(), Some("1,x&#39;y,"));
        let shadow = list(vec![Node::Each(
            path(&["items"]),
            s("name"),
            Box::new(list(vec![])),
        )]);
        assert!(matches!(render(&root(), &Vec::new(), &shadow), Err(Error::Shadowing)));
    }

    #[test]
    fn an_include_that_binds_a_name_twice_is_a_syntax_error() {
        // The parser refuses it; a tree built by hand is refused the same way,
        // before the partial is looked for.
        let t = list(vec![Node::Include(
            s("/p"),
            vec![(s("x"), path(&["name"])), (s("x"), path(&["n"]))],
        )]);
        let partials = vec![(s("/p"), None)];
        assert!(matches!(render(&root(), &partials, &t), Err(Error::Parse)));
        // With distinct names it is the partial that is missing.
        let t = list(vec![Node::Include(s("/p"), vec![(s("x"), path(&["name"])), (s("y"), path(&["n"]))])]);
        assert!(matches!(render(&root(), &Vec::new(), &t), Err(Error::Include)));
    }

    #[test]
    fn errors() {
        let undefined = list(vec![Node::Var(path(&["nope"]), Modifier::None)]);
        assert!(matches!(render(&root(), &Vec::new(), &undefined), Err(Error::UndefinedVariable)));
        let into_int = list(vec![Node::Var(path(&["n", "x"]), Modifier::None)]);
        assert!(matches!(render(&root(), &Vec::new(), &into_int), Err(Error::Type)));
        let arr = list(vec![Node::Var(path(&["items"]), Modifier::None)]);
        assert!(matches!(render(&root(), &Vec::new(), &arr), Err(Error::Type)));
        let unsecure = list(vec![Node::Unsecure(path(&["name"]))]);
        assert_eq!(render(&root(), &Vec::new(), &unsecure).ok().as_deref(), Some("<A&B>"));
    }
}
