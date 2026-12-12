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
pub(crate) mod context;
pub(crate) mod html_escape;
pub(crate) mod partials;
pub(crate) mod renderer;
pub(crate) mod value;
pub(crate) mod core_tree;
mod checked;

// Public modules
pub mod ast;
pub mod error;

pub use ast::{Location, ParseError, ParseErrorKind};
pub use error::{NatsuzoraError, Result};
use error::decode_utf8;
pub use checked::{render_checked, CheckedTemplate};
pub use partials::Partials;

use partials::Reached;
use renderer::Renderer;

type CoreValue<'a> = natsuzora_core::types::Value<'a>;
/// The partials as the core takes them.
type CorePartials<'a> = Vec<(&'a str, Option<&'a core_tree::CoreNodes>)>;

fn borrow_reached(held: &[Reached]) -> CorePartials<'_> {
    held.iter()
        .map(|(name, loaded)| (name.as_str(), loaded.as_ref().map(|l| &l.tree)))
        .collect()
}

/// A parsed template, ready to render many times. `Send + Sync`: one
/// template can render in several threads at once.
///
/// Parsing and rendering are done by the verified core (`natsuzora-core`);
/// see the `verified` module.
pub struct Template {
    pub(crate) source: String,
    pub(crate) nodes: core_tree::CoreNodes,
    /// The names its `include` tags give.
    pub(crate) includes: Vec<String>,
    pub(crate) partials: Option<Partials>,
    /// The AST with locations, built when it or the details of an error are
    /// asked for.
    legacy: std::sync::OnceLock<std::result::Result<ast::Template, ParseError>>,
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
    pub fn parse(source: &str) -> Result<Self> {
        match core_tree::parse(source) {
            Some(nodes) => Ok(Self {
                source: source.to_string(),
                includes: core_tree::include_names(&nodes),
                nodes,
                partials: None,
                legacy: std::sync::OnceLock::new(),
            }),
            None => Err(match ast::parse(source) {
                Err(e) => NatsuzoraError::ParseError(e),
                Ok(_) => NatsuzoraError::plain(natsuzora_core::types::Error::Parse),
            }),
        }
    }

    /// Parse a template given as bytes. Bytes that are not valid UTF-8 are a
    /// parse error (spec 2.0).
    pub fn parse_bytes(source: &[u8]) -> Result<Self> {
        Self::parse(decode_utf8(source)?)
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
    /// with them, and explain what it reports as an error (`fail` is given
    /// the partials, to say which one a refusal is about).
    pub(crate) fn run<T, E>(
        &self,
        data: &serde_json::Value,
        call: impl FnOnce(&core_tree::CoreNodes, &CoreValue, &CorePartials) -> std::result::Result<T, E>,
        fail: impl FnOnce(E, &[Reached]) -> NatsuzoraError,
    ) -> Result<T> {
        let value = natsuzora_core::json::from_serde(data);
        let held = self.reached();
        let prepared = borrow_reached(&held);
        call(&self.nodes, &value, &prepared).map_err(|e| fail(e, &held))
    }

    /// Render the template with the given JSON data.
    pub fn render(&self, data: &serde_json::Value) -> Result<String> {
        self.run(
            data,
            natsuzora_core::api::render_prepared,
            |kind, _| self.explain(data, kind),
        )
    }

    /// The details of an error the core reported: this crate's own renderer
    /// runs the template again and its error is used if it is of the same
    /// class.
    pub(crate) fn explain(
        &self,
        data: &serde_json::Value,
        kind: natsuzora_core::types::Error,
    ) -> NatsuzoraError {
        let detailed = self
            .legacy_ast()
            .ok()
            .and_then(|ast| Renderer::new(self.partials.as_ref()).render(ast, data).err());
        match detailed {
            Some(e) if e.core_kind() == kind => e,
            other => {
                // This renderer has its own copies of the partials, so it can
                // disagree with the core when a partial was edited on disk
                // between the two reads. Otherwise it is a bug of one of them.
                debug_assert!(
                    self.partials_edited(),
                    "the verified core reported {kind:?} where this crate's renderer gave {other:?}"
                );
                NatsuzoraError::plain(kind)
            }
        }
    }

    /// Whether a partial this template reaches has changed on disk since the
    /// core read it.
    fn partials_edited(&self) -> bool {
        let Some(partials) = &self.partials else {
            return false;
        };
        self.reached().iter().any(|(name, loaded)| {
            loaded
                .as_ref()
                .is_some_and(|l| !partials.unchanged_since_read(name, l))
        })
    }

    fn legacy_ast(&self) -> std::result::Result<&ast::Template, &ParseError> {
        self.legacy.get_or_init(|| ast::parse(&self.source)).as_ref()
    }

    /// The parsed template, with locations.
    ///
    /// # Panics
    ///
    /// If the AST cannot be built from a template the verified core accepted,
    /// which the differential tests say does not happen.
    pub fn ast(&self) -> &ast::Template {
        self.legacy_ast()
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
