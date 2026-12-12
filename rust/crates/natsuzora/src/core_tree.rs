//! The verified core's tree, as this crate uses it: reading a template and
//! listing the partials it names.

use natsuzora_core::types::{Node, Nodes};

pub(crate) type CoreNodes = Nodes;

/// The template as the core reads it, or `None` if it does not parse.
pub(crate) fn parse(source: &str) -> Option<CoreNodes> {
    natsuzora_core::parse::parse_chars(&natsuzora_core::parse::chars_of(source)).ok()
}

/// The names `include` tags in `nodes` give, at any depth, in order.
pub(crate) fn include_names(nodes: &Nodes) -> Vec<String> {
    fn walk(nodes: &Nodes, out: &mut Vec<String>) {
        let mut cursor = nodes;
        while let Nodes::Cons(head, tail) = cursor {
            match &**head {
                Node::Include(name, _) => out.push(name.clone()),
                Node::If(_, then_branch, else_branch) => {
                    walk(then_branch, out);
                    if let Some(branch) = else_branch {
                        walk(branch, out);
                    }
                }
                Node::Unless(_, body) | Node::Each(_, _, body) => walk(body, out),
                Node::Text(_) | Node::Var(..) | Node::Unsecure(_) => {}
            }
            cursor = tail;
        }
    }
    let mut out = Vec::new();
    walk(nodes, &mut out);
    out
}
