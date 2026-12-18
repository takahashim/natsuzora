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
/// for a partial, names none), with the state the analysis was in before it.
pub(crate) fn first_context_failure<'t>(
    policy: &natsuzora_core::html::Policy,
    nodes: &'t Nodes,
) -> Option<(&'t Node, natsuzora_core::html::Html)> {
    use natsuzora_core::html::{analyze_one, hclone, join_exec, Html};

    type Found<'t> = Option<(&'t Node, Html)>;

    /// The state after the nodes, or where the analysis fails (`None`
    /// inside: it fails, and no node can be named).
    fn walk<'t>(policy: &natsuzora_core::html::Policy, st: &Html, nodes: &'t Nodes) -> Result<Html, Found<'t>> {
        let mut cur = hclone(st);
        let mut cursor = nodes;
        while let Nodes::Cons(head, tail) = cursor {
            match analyze_one(policy, hclone(&cur), head) {
                Some((next, _)) => cur = next,
                None => return Err(Some(inside(policy, &cur, head).unwrap_or((&**head, cur)))),
            }
            cursor = tail;
        }
        Ok(cur)
    }

    /// A node inside the block `node` where the analysis fails from `st`.
    fn inside<'t>(policy: &natsuzora_core::html::Policy, st: &Html, node: &'t Node) -> Found<'t> {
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

/// The state the analysis is in just before `target` in `nodes` (as the
/// evaluation sees it: the body of an `each` is read from the state it
/// repeats in), starting from the text state.
pub(crate) fn state_before(
    policy: &natsuzora_core::html::Policy,
    nodes: &Nodes,
    target: &Node,
) -> Option<natsuzora_core::html::Html> {
    use natsuzora_core::html::{analyze_one, hclone, join_exec, Html};

    fn walk(policy: &natsuzora_core::html::Policy, st: &Html, nodes: &Nodes, target: &Node) -> Result<Html, Option<Html>> {
        let mut cur = hclone(st);
        let mut cursor = nodes;
        while let Nodes::Cons(head, tail) = cursor {
            if std::ptr::eq(&**head, target) {
                return Err(Some(cur));
            }
            if let Some(found) = inside(policy, &cur, head, target) {
                return Err(Some(found));
            }
            match analyze_one(policy, hclone(&cur), head) {
                Some((next, _)) => cur = next,
                None => return Err(None),
            }
            cursor = tail;
        }
        Ok(cur)
    }

    fn inside(policy: &natsuzora_core::html::Policy, st: &Html, node: &Node, target: &Node) -> Option<Html> {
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
                let end = match walk(policy, st, body, target) {
                    Err(found) => return found,
                    Ok(end) => end,
                };
                let s1 = join_exec(hclone(st), &end)?;
                return walk(policy, &s1, body, target).err().flatten();
            }
            _ => return None,
        };
        bodies.into_iter().find_map(|b| walk(policy, st, b, target).err().flatten())
    }

    walk(policy, &Html::Data, nodes, target).err().flatten()
}
