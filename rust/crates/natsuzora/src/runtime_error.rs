//! The details of a runtime error. The verified core reports the class of
//! an error (spec 6) and where it was: the node that failed, the names
//! visible there, and the `include`s being evaluated. This turns that into
//! this crate's errors: a location, the name that was not defined, the
//! include trace.
//!
//! What is accepted, and the class of every error, is the core's. If what
//! is found here is not of the core's class (a partial edited on disk
//! between two reads, say), the core's class is reported without details.

use crate::ast::{AstNode, Location, Modifier, Path};
use crate::core_tree::CoreNodes;
use crate::error::NatsuzoraError;
use crate::partials::Reached;
use crate::{CoreValue, Template};
use natsuzora_core::eval::{Failed, Failure};
use natsuzora_core::types::{Error, Node, Nodes};

type Found = Result<(), NatsuzoraError>;

impl Template {
    /// The error for what the core reported.
    pub(crate) fn explain(
        &self,
        failed: Failed<'_>,
        data: &serde_json::Value,
        root: &CoreValue<'_>,
        held: &[Reached],
    ) -> NatsuzoraError {
        let kind = failed.kind;
        let detailed = match &failed.at {
            Some(at) => self.describe(at, kind, root, held),
            // The data was refused before anything was evaluated.
            None => crate::data_check::why_refused(data),
        };
        match detailed {
            Some(e) if e.core_kind() == kind => e,
            other => {
                // The details of an `include` that failed (a partial that is
                // missing or does not parse) are found by reading the file
                // again, and a file can appear or change between the two
                // reads; so a disagreement is not an error. The core's class
                // is reported without details.
                let _ = other;
                NatsuzoraError::plain(kind)
            }
        }
    }

    /// The error at the node the core failed at, with the include trace if
    /// it is in a partial.
    fn describe(
        &self,
        at: &Failure<'_>,
        kind: Error,
        root: &CoreValue<'_>,
        held: &[Reached],
    ) -> Option<NatsuzoraError> {
        // The tree the node is in is the body of the innermost include.
        let node = match at.stack.last() {
            Some(name) => {
                let (_, loaded) = held.iter().find(|(n, _)| n == name)?;
                let loaded = loaded.as_ref()?;
                locate(&loaded.tree, loaded.ast()?.nodes(), at.node)?.clone()
            }
            None => locate(&self.nodes, self.ast_nodes().ok()?, at.node)?.clone(),
        };
        let seen = Seen {
            root: match root {
                CoreValue::Obj(kvs) => kvs,
                _ => return None,
            },
            locals: &at.scopes,
        };
        // Where the node is output, to say why a value is refused there.
        let tree = match at.stack.last() {
            Some(name) => &held.iter().find(|(n, _)| n == name)?.1.as_ref()?.tree,
            None => &self.nodes,
        };
        let state = crate::core_tree::state_before(&self.core_policy, tree, at.node);
        let error = self.describe_node(&node, kind, &seen, &at.stack, held, state.as_ref())?;
        Some(match (&error, &self.partials) {
            (NatsuzoraError::WithIncludeTrace { .. }, _) | (_, None) => error,
            (_, Some(_)) if at.stack.is_empty() => error,
            (_, Some(partials)) => NatsuzoraError::WithIncludeTrace {
                trace: partials.trace(&at.stack.iter().map(|s| s.to_string()).collect::<Vec<_>>()),
                source: Box::new(error),
            },
        })
    }

    fn describe_node(
        &self,
        node: &AstNode,
        kind: Error,
        seen: &Seen<'_, '_>,
        stack: &[&str],
        held: &[Reached],
        state: Option<&natsuzora_core::html::Html>,
    ) -> Option<NatsuzoraError> {
        match node {
            AstNode::Variable(n) => {
                let value = seen.resolve(&n.path, n.location);
                match value.and_then(|v| stringify(v, n.modifier).map(|()| text_of(v))) {
                    Err(e) => Some(e),
                    // The value has text: it is where it is output that fails.
                    Ok(text) if kind == Error::Context => Some(NatsuzoraError::ContextError {
                        message: match state {
                            Some(st) => crate::context_reason::value_reason(st, &text),
                            None => crate::error::CONTEXT_MESSAGE.to_string(),
                        },
                        location: n.location,
                    }),
                    Ok(_) => None,
                }
            }
            AstNode::Unsecure(n) => {
                let value = seen.resolve(&n.path, n.location);
                Some(value.and_then(|v| stringify(v, Modifier::None).map(drop)).err()?)
            }
            AstNode::If(n) => seen.resolve(&n.condition, n.location).err(),
            AstNode::Unless(n) => seen.resolve(&n.condition, n.location).err(),
            AstNode::Each(n) => match seen.resolve(&n.collection, n.location) {
                Err(e) => Some(e),
                Ok(CoreValue::Arr(_)) if kind == Error::Shadowing => seen.shadowing(&n.item_ident),
                Ok(CoreValue::Arr(_)) => None,
                Ok(other) => Some(NatsuzoraError::TypeError {
                    message: format!("Expected array, got {}", type_name(other)),
                }),
            },
            AstNode::Include(n) => {
                let Some(partials) = &self.partials else {
                    return Some(NatsuzoraError::IncludeError {
                        message: "Template loader not configured for include".to_string(),
                    });
                };
                if stack.contains(&n.name.as_str()) {
                    return Some(NatsuzoraError::IncludeError {
                        message: format!("Circular include detected: {}", n.name),
                    });
                }
                if let Err(e) = partials.get(&n.name) {
                    // A partial that does not parse is traced by its own name;
                    // the includes that led to it come first.
                    return Some(match e {
                        NatsuzoraError::WithIncludeTrace { source, .. } if !stack.is_empty() => {
                            let route: Vec<String> = stack
                                .iter()
                                .copied()
                                .chain([n.name.as_str()])
                                .map(|name| partials.describe(name))
                                .collect();
                            NatsuzoraError::WithIncludeTrace {
                                trace: route.join(" > "),
                                source,
                            }
                        }
                        other => other,
                    });
                }
                if kind == Error::Context {
                    return self.partial_context_error(&n.name, held);
                }
                // Arguments are evaluated in the caller's scope (spec 4.6).
                n.args.iter().find_map(|arg| seen.resolve(&arg.value, arg.location).err())
            }
            AstNode::Text(_) => None,
        }
    }

    /// The context error of the template (spec 4.7), at the node the
    /// analysis fails at.
    pub(crate) fn context_error(&self) -> NatsuzoraError {
        let failure = crate::core_tree::first_context_failure(&self.core_policy, &self.nodes);
        let location = failure
            .as_ref()
            .and_then(|(node, _)| locate(&self.nodes, self.ast_nodes().ok()?, node))
            .map(|n| n.location())
            .unwrap_or(Location::new(1, 1, 0));
        let message = match &failure {
            Some((node, st)) => crate::context_reason::static_reason(&self.core_policy, st, node),
            None => "the template must end in text: it ends inside a tag, an attribute value or a comment".to_string(),
        };
        NatsuzoraError::ContextError { message, location }
    }

    /// The context error of the partial `name` (spec 4.7.6), in its own text.
    fn partial_context_error(&self, name: &str, held: &[Reached]) -> Option<NatsuzoraError> {
        let partials = self.partials.as_ref()?;
        let (_, loaded) = held.iter().find(|(n, _)| n == name)?;
        let loaded = loaded.as_ref()?;
        let failure = crate::core_tree::first_context_failure(&self.core_policy, &loaded.tree);
        let location = failure
            .as_ref()
            .and_then(|(node, _)| locate(&loaded.tree, loaded.ast()?.nodes(), node))
            .map(|n| n.location())
            .unwrap_or(Location::new(1, 1, 0));
        let message = match &failure {
            Some((node, st)) => crate::context_reason::static_reason(&self.core_policy, st, node),
            None => crate::error::PARTIAL_CONTEXT_MESSAGE.to_string(),
        };
        Some(NatsuzoraError::WithIncludeTrace {
            trace: partials.describe(name),
            source: Box::new(NatsuzoraError::ContextError { message, location }),
        })
    }

    /// The nodes of the template with locations.
    fn ast_nodes(&self) -> Result<&[AstNode], &crate::ast::ParseError> {
        self.located().map(|t| t.nodes())
    }
}

/// The AST node that stands for `target` in `tree`: both are walked together,
/// since the AST was built from the tree node by node.
fn locate<'t>(tree: &CoreNodes, ast: &'t [AstNode], target: &Node) -> Option<&'t AstNode> {
    let mut cursor = tree;
    let mut index = 0;
    while let Nodes::Cons(head, tail) = cursor {
        let built = ast.get(index)?;
        if std::ptr::eq(&**head, target) {
            return Some(built);
        }
        let inner = match (&**head, built) {
            (Node::If(_, then_tree, else_tree), AstNode::If(block)) => {
                locate(then_tree, &block.then_branch, target).or_else(|| {
                    locate(else_tree.as_deref()?, block.else_branch.as_deref()?, target)
                })
            }
            (Node::Unless(_, body), AstNode::Unless(block)) => locate(body, &block.body, target),
            (Node::Each(_, _, body), AstNode::Each(block)) => locate(body, &block.body, target),
            _ => None,
        };
        if inner.is_some() {
            return inner;
        }
        cursor = tail;
        index += 1;
    }
    None
}

/// The names visible where a node failed.
struct Seen<'r, 's> {
    root: &'r [(&'r str, CoreValue<'r>)],
    locals: &'s [(&'s str, &'s CoreValue<'s>)],
}

impl<'v> Seen<'v, 'v> {
    /// A path (e.g. `user.profile.name`) as a variable tag reads it.
    fn resolve(&self, path: &Path, location: Location) -> Result<&'v CoreValue<'v>, NatsuzoraError> {
        let segments = path.segments();
        let first = &segments[0];
        let mut value: &CoreValue<'v> = self
            .locals
            .iter()
            .rev()
            .find(|(n, _)| n == first)
            .map(|(_, v)| *v)
            .or_else(|| self.root.iter().find(|(n, _)| n == first).map(|(_, v)| v))
            .ok_or_else(|| NatsuzoraError::UndefinedVariable {
                message: format!("Undefined variable: {first}"),
                location,
            })?;
        for key in &segments[1..] {
            value = match value {
                CoreValue::Obj(kvs) => kvs
                    .iter()
                    .find(|(k, _)| k == key)
                    .map(|(_, v)| v)
                    .ok_or_else(|| NatsuzoraError::UndefinedVariable {
                        message: format!("Undefined property: {key}"),
                        location,
                    })?,
                _ => {
                    return Err(NatsuzoraError::TypeError {
                        message: format!("Cannot access property '{key}' on non-object"),
                    })
                }
            };
        }
        Ok(value)
    }

    /// The error for an `each` that binds `name` where one is already bound
    /// (spec 5.2): in the root data, or in an outer scope.
    fn shadowing(&self, name: &str) -> Option<NatsuzoraError> {
        let origin = if self.root.iter().any(|(n, _)| *n == name) {
            "root data"
        } else if self.locals.iter().any(|(n, _)| *n == name) {
            "outer local scope"
        } else {
            return None;
        };
        Some(NatsuzoraError::ShadowingError {
            name: name.to_string(),
            origin: origin.to_string(),
        })
    }
}

/// Why a value has no text (spec 3.4, 4.4): only a string or an integer has
/// one. With `?`, null writes nothing; with `!`, null and the empty string
/// are errors.
fn stringify(value: &CoreValue<'_>, modifier: Modifier) -> Found {
    let error = |message: &str| {
        Err(NatsuzoraError::TypeError {
            message: message.to_string(),
        })
    };
    match (value, modifier) {
        (CoreValue::Null, Modifier::Nullable) => Ok(()),
        (CoreValue::Null, Modifier::Required) => {
            error("Cannot stringify null value with '!' modifier")
        }
        (CoreValue::Str(s), Modifier::Required) if s.is_empty() => {
            error("Cannot stringify empty string with '!' modifier")
        }
        (CoreValue::Str(_), _) | (CoreValue::Int(_), _) => Ok(()),
        (CoreValue::Float, _) => error("Cannot stringify a number that is not an integer"),
        (CoreValue::Null, Modifier::None) => {
            error("Cannot stringify null value without '?' modifier")
        }
        (CoreValue::Bool(_), _) => error("Cannot stringify boolean value"),
        (CoreValue::Arr(_), _) => error("Cannot stringify array"),
        (CoreValue::Obj(_), _) => error("Cannot stringify object"),
    }
}

/// The text of a value that has one (a string or an integer), as it is
/// output before escaping.
fn text_of(value: &CoreValue<'_>) -> String {
    match value {
        CoreValue::Str(s) => s.to_string(),
        CoreValue::Int(i) => i.to_string(),
        _ => String::new(),
    }
}

/// The type name for error messages (Ruby's class names, as the Ruby
/// implementation reports them).
fn type_name(value: &CoreValue<'_>) -> &'static str {
    match value {
        CoreValue::Null => "NilClass",
        CoreValue::Bool(true) => "TrueClass",
        CoreValue::Bool(false) => "FalseClass",
        CoreValue::Int(_) | CoreValue::Float => "Integer",
        CoreValue::Str(_) => "String",
        CoreValue::Arr(_) => "Array",
        CoreValue::Obj(_) => "Hash",
    }
}
