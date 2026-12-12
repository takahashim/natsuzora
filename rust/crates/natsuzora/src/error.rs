//! Error types for Natsuzora template engine.

use thiserror::Error;

// Re-export Location from natsuzora-ast
pub use crate::ast::Location;

/// All errors that can occur in Natsuzora
#[derive(Error, Debug)]
pub enum NatsuzoraError {
    /// A syntax error or a reserved word in a template or a partial, or
    /// bytes that are not valid UTF-8 (spec 2.0, 6).
    #[error("Parse error: {0}")]
    ParseError(#[from] crate::ast::ParseError),

    #[error("{message} at line {}, column {}", location.line, location.column)]
    UndefinedVariable { message: String, location: Location },

    #[error("Type error: {message}")]
    TypeError { message: String },

    #[error("Include error: {message}")]
    IncludeError { message: String },

    #[error(
        "Shadowing error: cannot shadow existing variable '{name}' (already defined in {origin})"
    )]
    ShadowingError { name: String, origin: String },

    /// A checked template (`Template::parse_checked`), or a partial it reaches,
    /// has `unsecure` output. A refusal by the checked API, not an error of the
    /// language: it is none of the five classes of spec 6, and the template is
    /// well formed.
    #[error(
        "Unsecure output is not allowed in a checked template at line {}, column {}",
        location.line,
        location.column
    )]
    UnsecureNotAllowed { location: Location },

    #[error("IO error: {0}")]
    IoError(#[from] std::io::Error),

    #[error("{source}\n  within include {trace}")]
    WithIncludeTrace {
        trace: String,
        #[source]
        source: Box<NatsuzoraError>,
    },
}

/// Result type alias for Natsuzora operations
pub type Result<T> = std::result::Result<T, NatsuzoraError>;
