//! Renderer for evaluating Natsuzora AST.
//!
//! The renderer walks the AST in template order and appends to one output
//! buffer. Whitespace control is already applied by the TokenProcessor, so
//! the renderer does no trimming. Values are borrowed from the data for the
//! whole render; nothing is copied but the text that is written.

use crate::ast::{AstNode, EachBlock, IncludeNode, Modifier, Template, VariableNode};
use crate::context::Context;
use crate::error::{NatsuzoraError, Result};
use crate::html_escape;
use crate::template_loader::TemplateLoader;
use crate::value::{check_data, is_truthy, text, type_name, Text};
use serde_json::Value;
use std::fmt::Write as _;

/// Renderer for evaluating Natsuzora AST
pub struct Renderer {
    template_loader: Option<TemplateLoader>,
}

impl Renderer {
    /// Create a new renderer
    pub fn new(template_loader: Option<TemplateLoader>) -> Self {
        Self { template_loader }
    }

    /// Render a template with the given data. The data is checked for
    /// forbidden values (spec 3.2) before anything is evaluated.
    pub fn render(&mut self, template: &Template, data: &Value) -> Result<String> {
        check_data(data)?;
        let mut context = Context::new(data)?;
        let mut out = String::new();
        self.render_nodes(template.nodes(), &mut context, &mut out)?;
        Ok(out)
    }

    fn render_nodes<'d>(
        &mut self,
        nodes: &[AstNode],
        context: &mut Context<'d>,
        out: &mut String,
    ) -> Result<()> {
        for node in nodes {
            match node {
                AstNode::Text(n) => out.push_str(&n.content),
                AstNode::Variable(n) => render_variable(n, context, out)?,
                AstNode::Unsecure(n) => {
                    let value = context.resolve(n.path.segments(), n.location)?;
                    write_text(text(value, Modifier::None)?, out, false);
                }
                AstNode::If(n) => {
                    let value = context.resolve(n.condition.segments(), n.location)?;
                    let branch = if is_truthy(value) {
                        Some(&n.then_branch)
                    } else {
                        n.else_branch.as_ref()
                    };
                    if let Some(branch) = branch {
                        self.render_nodes(branch, context, out)?;
                    }
                }
                AstNode::Unless(n) => {
                    let value = context.resolve(n.condition.segments(), n.location)?;
                    if !is_truthy(value) {
                        self.render_nodes(&n.body, context, out)?;
                    }
                }
                AstNode::Each(n) => self.render_each(n, context, out)?,
                AstNode::Include(n) => self.render_include(n, context, out)?,
            }
        }
        Ok(())
    }

    fn render_each<'d>(
        &mut self,
        node: &EachBlock,
        context: &mut Context<'d>,
        out: &mut String,
    ) -> Result<()> {
        let items = match context.resolve(node.collection.segments(), node.location)? {
            Value::Array(items) => items,
            other => {
                return Err(NatsuzoraError::TypeError {
                    message: format!("Expected array, got {}", type_name(other)),
                });
            }
        };
        let Some((first, rest)) = items.split_first() else {
            return Ok(());
        };

        // Shadowing is reported for a non-empty array, before the body
        // (Spec/Eval.lean, each_shadow). The binding is the same for every
        // element, so one check covers them all.
        context.check_shadowing(&node.item_ident)?;
        context.push(&node.item_ident, first);
        let mut result = self.render_nodes(&node.body, context, out);
        for item in rest {
            if result.is_err() {
                break;
            }
            context.rebind_innermost(item);
            result = self.render_nodes(&node.body, context, out);
        }
        context.pop(1);
        result
    }

    fn render_include<'d>(
        &mut self,
        node: &IncludeNode,
        context: &mut Context<'d>,
        out: &mut String,
    ) -> Result<()> {
        let loader = self
            .template_loader
            .as_mut()
            .ok_or_else(|| NatsuzoraError::IncludeError {
                message: "Template loader not configured for include".to_string(),
            })?;
        let partial = loader.load(&node.name)?;

        // Arguments are evaluated in the caller's scope, all before any is
        // bound, and may hide the caller's names (spec 4.6, 5.2).
        let args = node
            .args
            .iter()
            .map(|arg| {
                Ok((
                    arg.name.as_str(),
                    context.resolve(arg.value.segments(), arg.location)?,
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        for &(name, value) in &args {
            context.push(name, value);
        }

        loader.push_include(&node.name);
        let result = self
            .render_nodes(partial.nodes(), context, out)
            .map_err(|e| self.with_include_trace(e));
        if let Some(loader) = self.template_loader.as_mut() {
            loader.pop_include();
        }
        context.pop(args.len());
        result
    }

    /// Wrap an error from inside a partial with the include stack, once: the
    /// innermost partial's trace already names the whole stack.
    fn with_include_trace(&self, error: NatsuzoraError) -> NatsuzoraError {
        match (&error, self.template_loader.as_ref()) {
            (NatsuzoraError::WithIncludeTrace { .. }, _) | (_, None) => error,
            (_, Some(loader)) => NatsuzoraError::WithIncludeTrace {
                trace: loader.include_stack_trace(),
                source: Box::new(error),
            },
        }
    }
}

fn render_variable(node: &VariableNode, context: &Context<'_>, out: &mut String) -> Result<()> {
    let value = context.resolve(node.path.segments(), node.location)?;
    write_text(text(value, node.modifier)?, out, true);
    Ok(())
}

fn write_text(text: Text<'_>, out: &mut String, escape: bool) {
    match text {
        Text::Str(s) if escape => html_escape::escape_into(out, s),
        Text::Str(s) => out.push_str(s),
        // Digits and a minus sign need no escaping.
        Text::Integer(n) => {
            let _ = write!(out, "{n}");
        }
    }
}
