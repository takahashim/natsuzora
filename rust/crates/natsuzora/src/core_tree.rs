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

/// The annotations the verified core's analysis gives a template (spec 4.7).
pub(crate) type CoreAnns = Vec<natsuzora_core::html::Ann>;

/// The core's analysis of a template from the text state: its annotations,
/// or `None` for a context error.
pub(crate) fn analyze(policy: &natsuzora_core::html::Policy, nodes: &Nodes) -> Option<CoreAnns> {
    natsuzora_core::api::analyze_template(policy, nodes).ok()
}

/// The core's analysis of a partial (`partialOk`): its annotations, or
/// `None` if it is not a partial in context.
pub(crate) fn analyze_partial(policy: &natsuzora_core::html::Policy, nodes: &Nodes) -> Option<CoreAnns> {
    natsuzora_core::html::analyze_partial(policy, nodes)
}

/// Where the analysis of `nodes` fails, for an error message: the innermost
/// node it fails at, if one can be named (a template that ends in a tag,
/// for a partial, names none).
pub(crate) fn first_context_failure<'t>(
    policy: &natsuzora_core::html::Policy,
    nodes: &'t Nodes,
) -> Option<&'t Node> {
    use natsuzora_core::html::{analyze_one, hclone, join_exec, Html};

    /// The state after the nodes, or the node the analysis fails at (`None`
    /// inside: it fails, and no node can be named).
    fn walk<'t>(policy: &natsuzora_core::html::Policy, st: &Html, nodes: &'t Nodes) -> Result<Html, Option<&'t Node>> {
        let mut cur = hclone(st);
        let mut cursor = nodes;
        while let Nodes::Cons(head, tail) = cursor {
            match analyze_one(policy, hclone(&cur), head) {
                Some((next, _)) => cur = next,
                None => return Err(Some(inside(policy, &cur, head).unwrap_or(&**head))),
            }
            cursor = tail;
        }
        Ok(cur)
    }

    /// A node inside the block `node` where the analysis fails from `st`.
    fn inside<'t>(policy: &natsuzora_core::html::Policy, st: &Html, node: &'t Node) -> Option<&'t Node> {
        let bodies: Vec<&Nodes> = match node {
            Node::If(_, then_branch, else_branch) => {
                let mut v = vec![&**then_branch];
                if let Some(b) = else_branch {
                    v.push(&**b);
                }
                v
            }
            Node::Unless(_, body) => vec![&**body],
            Node::Each(_, _, body) => {
                return match walk(policy, st, body) {
                    Err(found) => found,
                    Ok(end) => {
                        let s1 = join_exec(hclone(st), &end)?;
                        walk(policy, &s1, body).err().flatten()
                    }
                };
            }
            _ => return None,
        };
        bodies.into_iter().find_map(|b| walk(policy, st, b).err().flatten())
    }

    walk(policy, &Html::Data, nodes).err().flatten()
}
