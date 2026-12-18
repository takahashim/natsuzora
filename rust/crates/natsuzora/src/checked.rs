//! Checked templates: no `unsecure` output anywhere.
//!
//! `Template::parse_checked` refuses a template that has `{[!unsecure ... ]}`
//! output anywhere (with `NatsuzoraError::UnsecureNotAllowed`, which is not a
//! parse error: the template is well formed), in any branch, and rendering a `CheckedTemplate` refuses it
//! if a partial it can reach has any. The partials are read and audited before
//! anything is evaluated. Then no character of the data reaches the output
//! unescaped: every `<`, `>`, `"` and `'` in the output is one that was
//! written in the template or in a partial. (Text written in a template is
//! trusted and output as it is.)
//!
//! The audit and that guarantee are proved for the code that runs
//! (`natsuzora-core`, `audit::render_checked`).

use crate::ast::{AstNode, Location};
use crate::error::{NatsuzoraError, Result};
use crate::partials::Reached;
use crate::{Partials, Refusal, Template};
use natsuzora_core::audit::{audit_nodes, Checked};

/// A template with no `unsecure` output, whose partials are all read and
/// audited when it is rendered, before anything is evaluated. Not a `Template`: nothing that takes
/// one can be given a `CheckedTemplate` by mistake, and the other way round.
pub struct CheckedTemplate {
    template: Template,
}

impl Template {
    /// Parse a template, refusing it if it has `unsecure` output anywhere
    /// (in a branch that may not be taken too).
    ///
    /// # Example
    ///
    /// ```rust
    /// use natsuzora::Template;
    /// use serde_json::json;
    ///
    /// let page = Template::parse_checked("<p>{[ name ]}</p>").unwrap();
    /// assert_eq!(page.render(&json!({"name": "<b>"})).unwrap(), "<p>&lt;b&gt;</p>");
    /// assert!(Template::parse_checked("{[!unsecure name ]}").is_err());
    /// ```
    pub fn parse_checked(source: &str) -> Result<CheckedTemplate> {
        Self::parse_checked_with_policy(source, &crate::Policy::default())
    }

    /// `parse_checked`, with this policy of output contexts (spec 4.7.7).
    pub fn parse_checked_with_policy(source: &str, policy: &crate::Policy) -> Result<CheckedTemplate> {
        let template = Template::parse_with_policy(source, policy)?;
        if audit_nodes(&template.nodes) {
            Ok(CheckedTemplate { template })
        } else {
            Err(rejection(first_unsecure(template.ast().nodes())))
        }
    }

    /// `parse_checked` for a template given as bytes.
    pub fn parse_bytes_checked(source: &[u8]) -> Result<CheckedTemplate> {
        Self::parse_checked(crate::error::decode_utf8(source)?)
    }
}

impl CheckedTemplate {
    /// Let the template include the partials of `partials`. They are audited
    /// when the template is rendered, before anything is evaluated.
    pub fn with_partials(mut self, partials: &Partials) -> Self {
        self.template = self.template.with_partials(partials);
        self
    }

    /// Render the template with the given JSON data, if the partials it can
    /// reach have no `unsecure` output either.
    pub fn render(&self, data: &serde_json::Value) -> Result<String> {
        self.template.run(data, |nodes, anns, value, prepared, policy| {
            natsuzora_core::audit::render_checked(nodes, anns, value, prepared, policy).map_err(|refused| match refused {
                Checked::Unsecure(which) => Refusal::Unsecure(which),
                Checked::Failed(failed) => Refusal::Failed(failed),
            })
        })
    }

    /// The parsed template.
    pub fn ast(&self) -> &crate::ast::Template {
        self.template.ast()
    }
}

impl Template {
    /// The error for the partial the core found `unsecure` output in (the
    /// index is into the partials it was given, which are `held`).
    pub(crate) fn partial_rejection(&self, which: Option<usize>, held: &[Reached]) -> NatsuzoraError {
        let (Some(partials), Some((name, loaded))) = (&self.partials, which.and_then(|k| held.get(k)))
        else {
            return unlocated();
        };
        // The location is the partial's own, in the text the core audited;
        // the trace says which partial.
        let location = loaded
            .as_ref()
            .and_then(|loaded| loaded.ast())
            .and_then(|ast| first_unsecure(ast.nodes()))
            .unwrap_or(Location::new(1, 1, 0));
        NatsuzoraError::WithIncludeTrace {
            trace: partials.describe(name),
            source: Box::new(rejection(Some(location))),
        }
    }
}

/// Parse and render in one call, refusing `unsecure` output.
pub fn render_checked(source: &str, data: &serde_json::Value) -> Result<String> {
    Template::parse_checked(source)?.render(data)
}

fn rejection(location: Option<Location>) -> NatsuzoraError {
    NatsuzoraError::UnsecureNotAllowed {
        location: location.unwrap_or(Location::new(1, 1, 0)),
    }
}

/// For an audit that failed with nothing to point at (which the audit's own
/// proof says does not happen).
fn unlocated() -> NatsuzoraError {
    rejection(None)
}

/// Where the first `unsecure` output is, in order.
fn first_unsecure(nodes: &[AstNode]) -> Option<Location> {
    for node in nodes {
        let found = match node {
            AstNode::Unsecure(n) => Some(n.location),
            AstNode::If(n) => first_unsecure(&n.then_branch).or_else(|| {
                n.else_branch
                    .as_ref()
                    .and_then(|branch| first_unsecure(branch))
            }),
            AstNode::Unless(n) => first_unsecure(&n.body),
            AstNode::Each(n) => first_unsecure(&n.body),
            AstNode::Text(_) | AstNode::Variable(_) | AstNode::Include(_) => None,
        };
        if found.is_some() {
            return found;
        }
    }
    None
}
