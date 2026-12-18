//! Error types for Natsuzora template engine.

use thiserror::Error;

// Re-export Location from natsuzora-ast
pub use crate::ast::Location;

/// All errors that can occur in Natsuzora
#[derive(Error, Debug)]
#[non_exhaustive]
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

    /// An interpolation where the output, read as HTML, does not allow one
    /// (spec 4.7): inside a tag but not in a quoted attribute value, in an
    /// event handler attribute, or one that makes a URL attribute's value
    /// start with a script scheme such as `javascript:`.
    #[error("Context error: {message} at line {}, column {}", location.line, location.column)]
    ContextError { message: String, location: Location },

    /// A checked template (`Template::parse_checked`), or a partial it reaches,
    /// has `unsecure` output. A refusal by the checked API, not an error of the
    /// language: it is none of the six classes of spec 6, and the template is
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

/// The message of a context error.
pub(crate) const CONTEXT_MESSAGE: &str = "interpolation is not allowed in this output context";
/// The message of a context error of a partial (spec 4.7.6).
pub(crate) const PARTIAL_CONTEXT_MESSAGE: &str =
    "a partial must start and end in text, with every interpolation allowed where it stands";

/// Result type alias for Natsuzora operations
pub type Result<T> = std::result::Result<T, NatsuzoraError>;

impl NatsuzoraError {
    /// The verified core's class of this error.
    pub(crate) fn core_kind(&self) -> natsuzora_core::types::Error {
        use natsuzora_core::types::Error;
        match self {
            // The refusal of a checked template is not one of the core's
            // classes; it is never the error of this crate's renderer, which
            // this maps.
            Self::ParseError(_) | Self::UnsecureNotAllowed { .. } => Error::Parse,
            Self::UndefinedVariable { .. } => Error::UndefinedVariable,
            Self::TypeError { .. } => Error::Type,
            Self::ShadowingError { .. } => Error::Shadowing,
            Self::ContextError { .. } => Error::Context,
            Self::IncludeError { .. } | Self::IoError(_) => Error::Include,
            Self::WithIncludeTrace { source, .. } => source.core_kind(),
        }
    }

    /// An error of the core's class with no details, for when this crate's own
    /// renderer cannot explain it (which the differential tests say does not
    /// happen).
    pub(crate) fn plain(kind: natsuzora_core::types::Error) -> Self {
        use natsuzora_core::types::Error;
        let start = Location::new(1, 1, 0);
        match kind {
            Error::Parse => Self::ParseError(crate::ast::ParseError::syntax(
                "syntax error in the template",
                start,
            )),
            Error::UndefinedVariable => Self::UndefinedVariable {
                message: "Undefined variable".to_string(),
                location: start,
            },
            Error::Type => Self::TypeError {
                message: "Type error".to_string(),
            },
            Error::Shadowing => Self::ShadowingError {
                name: String::new(),
                origin: "an outer scope".to_string(),
            },
            Error::Include => Self::IncludeError {
                message: "Include error".to_string(),
            },
            Error::Context => Self::ContextError {
                message: CONTEXT_MESSAGE.to_string(),
                location: start,
            },
        }
    }
}

/// Check that bytes are valid UTF-8 (RFC 3629). Anything else is a parse
/// error, reported before lexing (spec 2.0).
pub(crate) fn decode_utf8(bytes: &[u8]) -> Result<&str> {
    std::str::from_utf8(bytes).map_err(|e| {
        NatsuzoraError::ParseError(crate::ast::ParseError::syntax(
            format!("invalid UTF-8: {e}"),
            Location::of_invalid_utf8(bytes, &e),
        ))
    })
}
