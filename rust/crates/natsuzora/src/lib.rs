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

// Public modules
pub mod ast;
pub mod error;

pub use ast::{Location, ParseError, ParseErrorKind};
pub use error::{NatsuzoraError, Result};
pub use partials::Partials;

use renderer::Renderer;

/// A parsed template, ready to render many times. `Send + Sync`: one
/// template can render in several threads at once.
pub struct Template {
    ast: ast::Template,
    partials: Option<Partials>,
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
        Ok(Self {
            ast: ast::parse(source)?,
            partials: None,
        })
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

    /// Render the template with the given JSON data.
    pub fn render(&self, data: &serde_json::Value) -> Result<String> {
        Renderer::new(self.partials.as_ref()).render(&self.ast, data)
    }

    /// The parsed template.
    pub fn ast(&self) -> &ast::Template {
        &self.ast
    }
}

/// Check that bytes are valid UTF-8 (RFC 3629). Anything else is a parse
/// error, reported before lexing (spec 2.0).
pub(crate) fn decode_utf8(bytes: &[u8]) -> Result<&str> {
    std::str::from_utf8(bytes).map_err(|e| {
        // The position of the first invalid byte (spec 6.1): lines are split by
        // LF and columns count the characters before it on its line.
        let valid = &bytes[..e.valid_up_to()];
        let valid = std::str::from_utf8(valid).unwrap_or_default();
        let line_start = valid.rfind('\n').map_or(0, |i| i + 1);
        let location = Location::new(
            valid.matches('\n').count() + 1,
            valid[line_start..].chars().count() + 1,
            valid.len(),
        );
        NatsuzoraError::ParseError(ParseError::syntax(format!("invalid UTF-8: {e}"), location))
    })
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
        assert_eq!(e.message, "Unexpected character: '$'");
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
