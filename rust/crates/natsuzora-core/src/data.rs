//! The data check (spec 3.2): the root is an object, and every number in it
//! is an integer in -(2^53-1)..=2^53-1. Port of `RootOk` / `ValueOk` in
//! `formal/Natsuzora/Spec/Prim.lean`.
//!
//! A JSON number that is not an integer is a `Value::Float`; an integer
//! outside the range is a `Value::Int` that this check refuses.

use crate::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// `ValueOk`: the value, and everything inside it, fits the language's types.
/// (The elements are walked by index, `elems_ok` and `members_ok`, so that
/// each step is one unfolding.)
pub open spec fn value_ok(v: Value) -> bool
    decreases v, 1int,
{
    match v {
        Value::Int(i) => -9007199254740991 <= i && i <= 9007199254740991,
        Value::Float => false,
        Value::Arr(xs) => elems_ok(xs, 0),
        Value::Obj(kvs) => members_ok(kvs, 0),
        _ => true,
    }
}

/// The elements of an array from index `i` on.
pub open spec fn elems_ok<'a>(xs: Vec<Value<'a>>, i: int) -> bool
    decreases xs, xs@.len() - i,
{
    if i < 0 || i >= xs@.len() { true } else { value_ok(xs@[i]) && elems_ok(xs, i + 1) }
}

/// The values of an object from index `i` on.
pub open spec fn members_ok<'a>(kvs: Vec<(&'a str, Value<'a>)>, i: int) -> bool
    decreases kvs, kvs@.len() - i,
{
    if i < 0 || i >= kvs@.len() { true } else { value_ok(kvs@[i].1) && members_ok(kvs, i + 1) }
}

/// `RootOk`: an object, all of whose values are fine.
pub open spec fn root_ok(v: Value) -> bool {
    v is Obj && value_ok(v)
}

/// The members of an object value (none for anything else).
pub open spec fn root_of<'a>(v: Value) -> Seq<(&'a str, Value<'a>)> {
    match v {
        Value::Obj(kvs) => kvs@,
        _ => Seq::empty(),
    }
}

/// `value_ok`, executable.
pub fn check_value(v: &Value) -> (r: bool)
    ensures r == value_ok(*v),
    decreases *v, 1int,
{
    match v {
        Value::Int(i) => -9007199254740991 <= *i && *i <= 9007199254740991,
        Value::Float => false,
        Value::Arr(xs) => check_elems(xs),
        Value::Obj(kvs) => check_members(kvs),
        _ => true,
    }
}

/// `elems_ok(xs, 0)`, executable.
pub fn check_elems<'a>(xs: &Vec<Value<'a>>) -> (r: bool)
    ensures r == elems_ok(*xs, 0),
    decreases *xs, 2int,
{
    let mut k = 0;
    while k < xs.len()
        invariant
            k <= xs@.len(),
            elems_ok(*xs, 0) == elems_ok(*xs, k as int),
        decreases xs@.len() - k,
    {
        proof { reveal_with_fuel(elems_ok, 2); }
        if !check_value(&xs[k]) {
            return false;
        }
        k += 1;
    }
    proof { reveal_with_fuel(elems_ok, 2); }
    true
}

/// `members_ok(kvs, 0)`, executable.
pub fn check_members<'a>(kvs: &Vec<(&'a str, Value<'a>)>) -> (r: bool)
    ensures r == members_ok(*kvs, 0),
    decreases *kvs, 2int,
{
    let mut k = 0;
    while k < kvs.len()
        invariant
            k <= kvs@.len(),
            members_ok(*kvs, 0) == members_ok(*kvs, k as int),
        decreases kvs@.len() - k,
    {
        proof { reveal_with_fuel(members_ok, 2); }
        if !check_value(&kvs[k].1) {
            return false;
        }
        k += 1;
    }
    proof { reveal_with_fuel(members_ok, 2); }
    true
}

/// `root_ok`, executable.
pub fn check_root(v: &Value) -> (r: bool)
    ensures r == root_ok(*v),
{
    match v {
        Value::Obj(_) => check_value(v),
        _ => false,
    }
}

} // verus!
