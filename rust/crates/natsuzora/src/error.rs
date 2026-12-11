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
