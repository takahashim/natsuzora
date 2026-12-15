//! Natsuzora - A minimal, display-only template language
//!
//! Natsuzora is a template language designed for static HTML generation with:
//! - Safety-first design with HTML escaping by default
//! - Deterministic evaluation with no side effects
//! - Simple syntax for conditionals, loops, and includes
//!
//! # Example
//!
//! ```rust
//! use serde_json::json;
//!
//! let result = natsuzora::render(
//!     "Hello, {[ name ]}!",
//!     &json!({"name": "World"}),
//! ).unwrap();
//!
//! assert_eq!(result, "Hello, World!");
//! ```

//! A template is parsed once and rendered many times. Partials, the
//! templates that `include` names, come from a [`Partials`] handle that
//! templates share:
//!
//! ```rust,no_run
//! use natsuzora::{Partials, Template};
//! use serde_json::json;
//!
//! let partials = Partials::new("templates/shared")?;
//! let page = Template::parse("{[!include /components/header ]}")?.with_partials(&partials);
//! let html = page.render(&json!({}))?;
//! # Ok::<(), natsuzora::NatsuzoraError>(())
//! ```

// Internal modules
pub(crate) mod core_tree;
pub(crate) mod data_check;
pub(crate) mod partials;
mod checked;
mod context_reason;
mod policy;
mod runtime_error;

// Public modules
pub mod ast;
pub mod error;

pub use ast::{Location, ParseError, ParseErrorKind};
pub use error::{NatsuzoraError, Result};
use error::decode_utf8;
pub use checked::{render_checked, CheckedTemplate};
pub use partials::Partials;
pub use policy::Policy;

use partials::Reached;

pub(crate) type CoreValue<'a> = natsuzora_core::types::Value<'a>;
pub(crate) type CorePolicy = natsuzora_core::html::Policy;
/// The partials as the core takes them.
type CorePartials<'a> = Vec<natsuzora_core::eval::PartialRef<'a>>;

/// Why the core did not render: it failed, or a checked template was refused.
pub(crate) enum Refusal<'a> {
    Failed(natsuzora_core::eval::Failed<'a>),
    /// A checked template: the index of the partial with `unsecure` output.
    Unsecure(Option<usize>),
}

/// The partials reached, with their analyses under the template's policy.
fn borrow_reached<'a>(held: &'a [Reached], analyses: &'a [Option<std::sync::Arc<Option<core_tree::CoreAnns>>>]) -> CorePartials<'a> {
    held.iter()
        .zip(analyses)
        .map(|((name, loaded), anns)| {
            (
                name.as_str(),
                loaded.as_ref().map(|l| (&l.tree, anns.as_ref().and_then(|a| a.as_ref().as_ref()))),
            )
        })
        .collect()
}

/// A parsed template, ready to render many times. `Send + Sync`: one
/// template can render in several threads at once.
///
/// Parsing and rendering are done by the verified core (`natsuzora-core`);
/// this crate explains its errors (`runtime_error`).
pub struct Template {
    pub(crate) source: String,
    pub(crate) nodes: core_tree::CoreNodes,
    /// What the analysis of the output context (spec 4.7) gives the core.
    pub(crate) anns: core_tree::CoreAnns,
    pub(crate) policy: Policy,
    pub(crate) core_policy: CorePolicy,
    /// The names its `include` tags give.
    pub(crate) includes: Vec<String>,
    pub(crate) partials: Option<Partials>,
    /// The AST with locations, built when it or the details of an error are
    /// asked for.
    located: std::sync::OnceLock<std::result::Result<ast::Template, ParseError>>,
}

impl Template {
    /// Parse a template.
    ///
    /// # Example
    ///
    /// ```rust
    /// use serde_json::json;
    ///
    /// let tmpl = natsuzora::Template::parse("Hello, {[ name ]}!").unwrap();
    /// let result = tmpl.render(&json!({"name": "Alice"})).unwrap();
    /// assert_eq!(result, "Hello, Alice!");
    /// ```
    ///
    /// The template is read with the default policy of output contexts
    /// (spec 4.7), which forbids and allows nothing in addition: an
    /// interpolation where the context forbids it is a context error,
    /// reported here, with the reason.
    pub fn parse(source: &str) -> Result<Self> {
        Self::parse_with_policy(source, &Policy::default())
    }

    /// Parse a template, with this policy of output contexts (spec 4.7.7).
    pub fn parse_with_policy(source: &str, policy: &Policy) -> Result<Self> {
        let Some(nodes) = core_tree::parse(source) else {
            return Err(match ast::parse(source) {
                Err(e) => NatsuzoraError::ParseError(e),
                Ok(_) => NatsuzoraError::plain(natsuzora_core::types::Error::Parse),
            });
        };
        let core_policy = policy.core();
        let template = Self {
            source: source.to_string(),
            includes: core_tree::include_names(&nodes),
            anns: Vec::new(),
            nodes,
            policy: policy.clone(),
            core_policy,
            partials: None,
            located: std::sync::OnceLock::new(),
        };
        match core_tree::analyze(&template.core_policy, &template.nodes) {
            Some(anns) => Ok(Self { anns, ..template }),
            None => Err(template.context_error()),
        }
    }

    /// Parse a template given as bytes. Bytes that are not valid UTF-8 are a
    /// parse error (spec 2.0).
    pub fn parse_bytes(source: &[u8]) -> Result<Self> {
        Self::parse(decode_utf8(source)?)
    }

    /// `parse_with_policy` for a template given as bytes.
    pub fn parse_bytes_with_policy(source: &[u8], policy: &Policy) -> Result<Self> {
        Self::parse_with_policy(decode_utf8(source)?, policy)
    }

    /// The policy of output contexts the template was read with.
    pub fn policy(&self) -> &Policy {
        &self.policy
    }

    /// Let the template include the partials of `partials`. Without them,
    /// evaluating an `include` is an include error.
    pub fn with_partials(mut self, partials: &Partials) -> Self {
        self.partials = Some(partials.clone());
        self
    }

    /// The partials the template can reach, kept by `Partials` once read.
    pub(crate) fn reached(&self) -> Vec<Reached> {
        match &self.partials {
            Some(partials) => partials.reachable(&self.includes),
            None => Vec::new(),
        }
    }

    /// Read the data and the partials the template can reach, call the core
    /// with them, and explain what it reports as an error.
    pub(crate) fn run(
        &self,
        data: &serde_json::Value,
        call: impl for<'a> FnOnce(
            &'a core_tree::CoreNodes,
            &'a core_tree::CoreAnns,
            &'a CoreValue<'a>,
            &CorePartials<'a>,
            &CorePolicy,
        ) -> std::result::Result<String, Refusal<'a>>,
    ) -> Result<String> {
        let value = natsuzora_core::json::from_serde(data);
        let held = self.reached();
        let analyses: Vec<_> = held
            .iter()
            .map(|(_, loaded)| loaded.as_ref().map(|l| l.analysis(&self.policy, &self.core_policy)))
            .collect();
        let prepared = borrow_reached(&held, &analyses);
        call(&self.nodes, &self.anns, &value, &prepared, &self.core_policy).map_err(|refusal| match refusal {
            Refusal::Failed(failed) => self.explain(failed, data, &value, &held),
            Refusal::Unsecure(which) => self.partial_rejection(which, &held),
        })
    }

    /// Render the template with the given JSON data.
    pub fn render(&self, data: &serde_json::Value) -> Result<String> {
        self.run(data, |nodes, anns, value, prepared, policy| {
            natsuzora_core::api::render_prepared_detailed(nodes, anns, value, prepared, policy)
                .map_err(Refusal::Failed)
        })
    }

    /// The AST with locations, built the first time it is asked for.
    pub(crate) fn located(&self) -> std::result::Result<&ast::Template, &ParseError> {
        self.located.get_or_init(|| ast::parse(&self.source)).as_ref()
    }

    /// The parsed template, with locations.
    ///
    /// # Panics
    ///
    /// If the AST cannot be built from a template the verified core accepted,
    /// which the differential tests say does not happen.
    pub fn ast(&self) -> &ast::Template {
        self.located()
            .expect("the AST of a template the verified parser accepts can be built")
    }
}

/// Parse and render in one call.
///
/// # Example
///
/// ```rust
/// use serde_json::json;
///
/// let result = natsuzora::render(
///     "Hello, {[ name ]}!",
///     &json!({"name": "World"}),
/// ).unwrap();
///
/// assert_eq!(result, "Hello, World!");
/// ```
pub fn render(source: &str, data: &serde_json::Value) -> Result<String> {
    Template::parse(source)?.render(data)
}

/// Parse and render in one call, with this policy of output contexts
/// (spec 4.7.7).
pub fn render_with_policy(source: &str, data: &serde_json::Value, policy: &Policy) -> Result<String> {
    Template::parse_with_policy(source, policy)?.render(data)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn test_template_is_send_and_sync() {
        fn assert_send_sync<T: Send + Sync>() {}
        assert_send_sync::<Template>();
    }

    #[test]
    fn test_template_reuse() {
        let tmpl = Template::parse("Hello, {[ name ]}!").unwrap();

        let result1 = tmpl.render(&json!({"name": "Alice"})).unwrap();
        assert_eq!(result1, "Hello, Alice!");

        let result2 = tmpl.render(&json!({"name": "Bob"})).unwrap();
        assert_eq!(result2, "Hello, Bob!");
    }

    fn parse_error(source: &[u8]) -> ParseError {
        match Template::parse_bytes(source) {
            Err(NatsuzoraError::ParseError(e)) => e,
            Err(e) => panic!("expected a parse error, got {e:?}"),
            Ok(_) => panic!("expected a parse error, got a template"),
        }
    }

    #[test]
    fn test_parse_error_keeps_location() {
        let e = parse_error("あ\n  {[ $ ]}".as_bytes());
        assert_eq!(e.kind, ParseErrorKind::Syntax);
        assert!(e.message.contains("Unexpected character '$'"), "{}", e.message);
        assert_eq!((e.location.line, e.location.column), (2, 6));
    }

    #[test]
    fn test_reserved_word_kind() {
        let e = parse_error(b"{[ if ]}");
        assert_eq!(e.kind, ParseErrorKind::ReservedWord);
        assert_eq!((e.location.line, e.location.column), (1, 4));
    }

    #[test]
    fn test_invalid_utf8_location() {
        let e = parse_error(b"a\n\xE3\x81\x82b\xFF");
        assert_eq!(e.kind, ParseErrorKind::Syntax);
        assert_eq!((e.location.line, e.location.column), (2, 3));
        assert_eq!(e.location.byte_offset, 6);
    }
}
