//! Data types of the language: input values (spec 3), the AST
//! (`Spec/Types.lean`), and the five error classes (spec 6).

use vstd::prelude::*;

verus! {

broadcast use vstd::std_specs::vec::group_vec_axioms;

/// spec.md section 6. `ReservedWordError` is a `Parse`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Error {
    Parse,
    UndefinedVariable,
    Type,
    Shadowing,
    Include,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Modifier {
    None,
    Nullable,
    Required,
}

/// An input value (spec 3.2), after the data check: floating point
/// numbers do not occur here.
pub enum Value {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<Value>),
    Obj(Vec<(String, Value)>),
}

/// A path such as `user.name`.
pub type Path = Vec<String>;

/// The nodes of a template, as a list.
pub enum Nodes {
    Nil,
    Cons(Box<Node>, Box<Nodes>),
}

pub enum Node {
    Text(String),
    Var(Path, Modifier),
    Unsecure(Path),
    If(Path, Box<Nodes>, Option<Box<Nodes>>),
    Unless(Path, Box<Nodes>),
    Each(Path, String, Box<Nodes>),
}

} // verus!
