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
//!     json!({"name": "World"}),
//! ).unwrap();
//!
//! assert_eq!(result, "Hello, World!");
//! ```

// Internal modules
pub(crate) mod context;
pub(crate) mod html_escape;
pub(crate) mod renderer;
pub(crate) mod template_loader;
pub(crate) mod value;

// Public modules
pub mod ast;
pub mod error;

pub use ast::{IncludeLoader, LoaderError, Location, Modifier, ParseError, Template};
pub use error::{NatsuzoraError, Result};

use renderer::Renderer;
use template_loader::TemplateLoader;
use value::Value;

use std::path::Path;

/// Main template struct for parsing once and rendering multiple times
pub struct Natsuzora {
    template: Template,
    include_root: Option<std::path::PathBuf>,
}

impl Natsuzora {
    /// Parse a template source string
    ///
    /// # Example
    ///
    /// ```rust
    /// use serde_json::json;
    ///
    /// let tmpl = natsuzora::Natsuzora::parse("Hello, {[ name ]}!").unwrap();
    /// let result = tmpl.render(json!({"name": "Alice"})).unwrap();
    /// assert_eq!(result, "Hello, Alice!");
    /// ```
    pub fn parse(source: &str) -> Result<Self> {
        let template = crate::ast::parse(source).map_err(|e| NatsuzoraError::ParseError {
            message: e.to_string(),
            location: Location::default(),
        })?;
        Ok(Self {
            template,
            include_root: None,
        })
    }

    /// Parse a template given as bytes. Bytes that are not valid UTF-8 are a
    /// parse error (spec 2.0).
    pub fn parse_bytes(source: &[u8]) -> Result<Self> {
        Self::parse(decode_utf8(source)?)
    }

    /// Parse a template given as bytes, with include support.
    pub fn parse_bytes_with_includes(
        source: &[u8],
        include_root: impl AsRef<Path>,
    ) -> Result<Self> {
        Self::parse_with_includes(decode_utf8(source)?, include_root)
    }

    /// Parse a template with include support
    ///
    /// # Example
    ///
    /// ```rust,ignore
    /// let tmpl = natsuzora::Natsuzora::parse_with_includes(
    ///     "{[!include /components/header]}",
    ///     "templates/shared",
    /// ).unwrap();
    /// ```
    pub fn parse_with_includes(source: &str, include_root: impl AsRef<Path>) -> Result<Self> {
        let template = crate::ast::parse(source).map_err(|e| NatsuzoraError::ParseError {
            message: e.to_string(),
            location: Location::default(),
        })?;
        Ok(Self {
            template,
            include_root: Some(include_root.as_ref().to_path_buf()),
        })
    }

    /// Render the template with the given JSON data
    pub fn render(&self, data: serde_json::Value) -> Result<String> {
        let value = Value::from_json(data)?;
        let loader = self
            .include_root
            .as_ref()
            .map(TemplateLoader::new)
            .transpose()?;
        let mut renderer = Renderer::new(loader);
        renderer.render(&self.template, value)
    }

    /// Get a reference to the parsed template
    pub fn template(&self) -> &Template {
        &self.template
    }
}

/// Check that bytes are valid UTF-8 (RFC 3629). Anything else is a parse
/// error, reported before lexing (spec 2.0).
pub(crate) fn decode_utf8(bytes: &[u8]) -> Result<&str> {
    std::str::from_utf8(bytes).map_err(|e| NatsuzoraError::ParseError {
        message: format!("invalid UTF-8: {e}"),
        location: Location::default(),
    })
}

/// Convenience function: parse and render bytes in one call.
/// Bytes that are not valid UTF-8 are a parse error (spec 2.0).
pub fn render_bytes(source: &[u8], data: serde_json::Value) -> Result<String> {
    Natsuzora::parse_bytes(source)?.render(data)
}

/// Convenience function: parse and render bytes with include support.
pub fn render_bytes_with_includes(
    source: &[u8],
    data: serde_json::Value,
    include_root: impl AsRef<Path>,
) -> Result<String> {
    Natsuzora::parse_bytes_with_includes(source, include_root)?.render(data)
}

/// Convenience function: parse and render in one call
///
/// # Example
///
/// ```rust
/// use serde_json::json;
///
/// let result = natsuzora::render(
///     "Hello, {[ name ]}!",
///     json!({"name": "World"}),
/// ).unwrap();
///
/// assert_eq!(result, "Hello, World!");
/// ```
pub fn render(source: &str, data: serde_json::Value) -> Result<String> {
    Natsuzora::parse(source)?.render(data)
}

/// Convenience function: parse and render with include support
///
/// # Example
///
/// ```rust,ignore
/// use serde_json::json;
///
/// let result = natsuzora::render_with_includes(
///     "{[!include /components/header]}",
///     json!({}),
///     "templates/shared",
/// ).unwrap();
/// ```
pub fn render_with_includes(
    source: &str,
    data: serde_json::Value,
    include_root: impl AsRef<Path>,
) -> Result<String> {
    Natsuzora::parse_with_includes(source, include_root)?.render(data)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn test_template_reuse() {
        let tmpl = Natsuzora::parse("Hello, {[ name ]}!").unwrap();

        let result1 = tmpl.render(json!({"name": "Alice"})).unwrap();
        assert_eq!(result1, "Hello, Alice!");

        let result2 = tmpl.render(json!({"name": "Bob"})).unwrap();
        assert_eq!(result2, "Hello, Bob!");
    }
}
