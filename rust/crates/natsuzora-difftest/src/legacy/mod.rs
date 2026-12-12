//! The parser this crate had before the verified core, kept as a test
//! oracle: the differential tests compare what `natsuzora::ast::parse` builds
//! (the AST with locations, and the location and kind of an error) with it.
//! Not part of any published API.

mod lexer;
mod parser;
mod token;
mod trim;

use natsuzora::ast::{Location, ParseError, Template};

/// Reserved words that cannot be used as identifiers.
const RESERVED_WORDS: &[&str] = &[
    "if", "unless", "else", "each", "as", "unsecure", "true", "false", "null", "include", "in",
    "of",
];

/// Validate an identifier (not reserved, not starting with underscore).
pub(crate) fn validate_identifier(name: &str, location: Location) -> Result<(), ParseError> {
    if RESERVED_WORDS.contains(&name) {
        return Err(ParseError::reserved_word(name, location));
    }
    if name.starts_with('_') {
        return Err(ParseError::underscore_identifier(name, location));
    }
    Ok(())
}

/// Parse a template source string into an AST, as the old parser did.
pub fn parse(source: &str) -> Result<Template, ParseError> {
    parser::parse(lexer::tokenize(source)?)
}
