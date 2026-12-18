//! Data types of the language: input values (spec 3), the AST
//! (`Spec/Types.lean`), and the six error classes (spec 6).

use vstd::prelude::*;

verus! {

broadcast use vstd::std_specs::vec::group_vec_axioms;

/// spec.md section 6. `ReservedWordError` is a `Parse`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Error {
    Parse,
    UndefinedVariable,
    Type,
    Shadowing,
    Include,
    /// An interpolation where the output context forbids it (spec 4.7).
    Context,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Modifier {
    None,
    Nullable,
    Required,
}

/// An input value (spec 3): what a JSON document gives. A number that is
/// not an integer is `Float` (spec 3.2 forbids it; `data::root_ok` rejects it
/// before anything is evaluated). An `Int` outside the safe range is forbidden
/// too and rejected the same way.
pub enum Value<'a> {
    Null,
    Bool(bool),
    Int(i64),
    /// A number that is not an integer (its value does not matter).
    Float,
    Str(&'a str),
    Arr(Vec<Value<'a>>),
    Obj(Vec<(&'a str, Value<'a>)>),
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
    /// `include`: the partial's name (with its slashes) and the arguments.
    Include(String, Vec<(String, Path)>),
}

// ---- The specification's view of the AST ----
//
// The parser specification builds names and texts, which an executable
// `String` cannot be built from in a spec. So the specification works on
// these `Seq<char>` mirrors, and each executable node is related to its
// mirror by `view_node`.

pub ghost enum SNodes {
    Nil,
    Cons(Box<SNode>, Box<SNodes>),
}

pub ghost enum SNode {
    Text(Seq<char>),
    Var(Seq<Seq<char>>, Modifier),
    Unsecure(Seq<Seq<char>>),
    If(Seq<Seq<char>>, Box<SNodes>, Option<Box<SNodes>>),
    Unless(Seq<Seq<char>>, Box<SNodes>),
    Each(Seq<Seq<char>>, Seq<char>, Box<SNodes>),
    Include(Seq<char>, Seq<(Seq<char>, Seq<Seq<char>>)>),
}

pub open spec fn view_path(p: Seq<String>) -> Seq<Seq<char>> {
    Seq::new(p.len(), |i: int| p[i]@)
}

pub open spec fn view_args(a: Seq<(String, Path)>) -> Seq<(Seq<char>, Seq<Seq<char>>)> {
    Seq::new(a.len(), |k: int| (a[k].0@, view_path(a[k].1@)))
}

pub open spec fn view_node(n: Node) -> SNode
    decreases n,
{
    match n {
        Node::Text(s) => SNode::Text(s@),
        Node::Var(p, m) => SNode::Var(view_path(p@), m),
        Node::Unsecure(p) => SNode::Unsecure(view_path(p@)),
        Node::If(p, t, e) => SNode::If(view_path(p@), Box::new(view_nodes(*t)), match e {
            Some(b) => Some(Box::new(view_nodes(*b))),
            None => None,
        }),
        Node::Unless(p, b) => SNode::Unless(view_path(p@), Box::new(view_nodes(*b))),
        Node::Each(p, name, b) => SNode::Each(view_path(p@), name@, Box::new(view_nodes(*b))),
        Node::Include(name, args) => SNode::Include(name@, view_args(args@)),
    }
}

pub open spec fn view_nodes(ns: Nodes) -> SNodes
    decreases ns,
{
    match ns {
        Nodes::Nil => SNodes::Nil,
        Nodes::Cons(h, t) => SNodes::Cons(Box::new(view_node(*h)), Box::new(view_nodes(*t))),
    }
}

} // verus!

/// Dropping a list of nodes one node at a time, not by recursing down the
/// list: a template with many nodes in a row must not use a stack frame for
/// each of them.
impl Drop for Nodes {
    fn drop(&mut self) {
        let mut rest = match self {
            Nodes::Cons(_, tail) => std::mem::replace(&mut **tail, Nodes::Nil),
            Nodes::Nil => return,
        };
        // Each `rest` is taken apart before it is dropped, so what drops is a
        // node and an empty tail.
        while let Nodes::Cons(_, tail) = &mut rest {
            let next = std::mem::replace(&mut **tail, Nodes::Nil);
            rest = next;
        }
    }
}
