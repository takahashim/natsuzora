//! The AST of a Natsuzora template, with locations.
//!
//! Parsing is done by the verified core (`natsuzora-core`); `build` makes the
//! AST from what it read, and `diagnose` says why a template does not parse.

mod build;
mod diagnose;

use std::error::Error;

use thiserror::Error;

// ============================================================================
// Location
// ============================================================================

/// Location in source code (1-indexed).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Location {
    pub line: usize,
    pub column: usize,
    pub byte_offset: usize,
}

impl Location {
    pub fn new(line: usize, column: usize, byte_offset: usize) -> Self {
        Self {
            line,
            column,
            byte_offset,
        }
    }

    /// Where the first invalid byte of `bytes` is (spec 6.1): lines are
    /// split by LF, and the column counts the characters before the byte on
    /// its line.
    pub(crate) fn of_invalid_utf8(bytes: &[u8], error: &std::str::Utf8Error) -> Self {
        let valid = std::str::from_utf8(&bytes[..error.valid_up_to()]).unwrap_or_default();
        let line_start = valid.rfind('\n').map_or(0, |i| i + 1);
        Self::new(
            valid.matches('\n').count() + 1,
            valid[line_start..].chars().count() + 1,
            valid.len(),
        )
    }
}

// ============================================================================
// AST Nodes
// ============================================================================

/// A parsed template consisting of the linear list of nodes.
#[derive(Debug, Clone)]
pub struct Template {
    nodes: Vec<AstNode>,
    location: Location,
}

impl Template {
    pub fn new(nodes: Vec<AstNode>, location: Location) -> Self {
        Self { nodes, location }
    }

    pub fn nodes(&self) -> &[AstNode] {
        &self.nodes
    }

    pub fn location(&self) -> Location {
        self.location
    }
}

#[derive(Debug, Clone)]
pub enum AstNode {
    Text(TextNode),
    Variable(VariableNode),
    Unsecure(UnsecureNode),
    If(IfBlock),
    Unless(UnlessBlock),
    Each(EachBlock),
    Include(IncludeNode),
}

impl AstNode {
    pub fn location(&self) -> Location {
        match self {
            AstNode::Text(n) => n.location,
            AstNode::Variable(n) => n.location,
            AstNode::Unsecure(n) => n.location,
            AstNode::If(n) => n.location,
            AstNode::Unless(n) => n.location,
            AstNode::Each(n) => n.location,
            AstNode::Include(n) => n.location,
        }
    }
}

/// Raw text content.
#[derive(Debug, Clone)]
pub struct TextNode {
    pub content: String,
    pub location: Location,
}

/// Variable output: {[ path ]} or {[ path? ]} or {[ path! ]}
#[derive(Debug, Clone)]
pub struct VariableNode {
    pub path: Path,
    pub modifier: Modifier,
    pub location: Location,
}

/// Unsecure (unescaped) output: {[!unsecure path ]}
#[derive(Debug, Clone)]
pub struct UnsecureNode {
    pub path: Path,
    pub location: Location,
}

/// Conditional block: {[#if condition]} ... {[#else]} ... {[/if]}
#[derive(Debug, Clone)]
pub struct IfBlock {
    pub condition: Path,
    pub then_branch: Vec<AstNode>,
    pub else_branch: Option<Vec<AstNode>>,
    pub location: Location,
}

/// Inverse conditional block: {[#unless condition]} ... {[/unless]}
#[derive(Debug, Clone)]
pub struct UnlessBlock {
    pub condition: Path,
    pub body: Vec<AstNode>,
    pub location: Location,
}

/// Loop block: {[#each collection as item]} ... {[/each]}
#[derive(Debug, Clone)]
pub struct EachBlock {
    pub collection: Path,
    pub item_ident: String,
    pub body: Vec<AstNode>,
    pub location: Location,
}

/// Include directive: {[!include /path key=value ]}
#[derive(Debug, Clone)]
pub struct IncludeNode {
    pub name: String,
    pub args: Vec<IncludeArg>,
    pub location: Location,
}

/// Include argument: key=value
#[derive(Debug, Clone)]
pub struct IncludeArg {
    pub name: String,
    pub value: Path,
    pub location: Location,
}

/// Variable modifier for null/empty handling.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Modifier {
    /// No modifier: null causes error.
    #[default]
    None,
    /// `?` modifier: null outputs empty string.
    Nullable,
    /// `!` modifier: null or empty string causes error.
    Required,
}

/// A dot-separated path (e.g., user.profile.name).
#[derive(Debug, Clone)]
pub struct Path {
    segments: Vec<String>,
    location: Location,
}

impl Path {
    pub fn new(segments: Vec<String>, location: Location) -> Self {
        Self { segments, location }
    }

    pub fn segments(&self) -> &[String] {
        &self.segments
    }

    pub fn is_empty(&self) -> bool {
        self.segments.is_empty()
    }

    pub fn location(&self) -> Location {
        self.location
    }

    /// Returns the path as a dot-separated string.
    pub fn as_str(&self) -> String {
        self.segments.join(".")
    }
}

// ============================================================================
// Errors
// ============================================================================

/// What kind of syntax error a `ParseError` is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParseErrorKind {
    /// Any syntax error but the use of a reserved word.
    Syntax,
    /// A reserved word where an identifier is expected (spec 2.2).
    ReservedWord,
}

/// A syntax error: what went wrong, and where.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error("{message} at line {}, column {}", location.line, location.column)]
pub struct ParseError {
    pub kind: ParseErrorKind,
    pub message: String,
    pub location: Location,
}

impl ParseError {
    pub fn syntax(message: impl Into<String>, location: Location) -> Self {
        Self {
            kind: ParseErrorKind::Syntax,
            message: message.into(),
            location,
        }
    }

    pub fn reserved_word(word: &str, location: Location) -> Self {
        Self {
            kind: ParseErrorKind::ReservedWord,
            message: format!("reserved word '{word}' cannot be used as identifier"),
            location,
        }
    }

    pub fn underscore_identifier(name: &str, location: Location) -> Self {
        Self::syntax(
            format!("identifier cannot start with underscore: '{name}'"),
            location,
        )
    }
}

/// Reserved words that cannot be used as identifiers.
const RESERVED_WORDS: &[&str] = &[
    "if", "unless", "else", "each", "as", "unsecure", "true", "false", "null", "include", "in",
    "of",
];

/// Check if a word is reserved.
fn is_reserved_word(word: &str) -> bool {
    RESERVED_WORDS.contains(&word)
}

// ============================================================================
// Parsing (public API)
// ============================================================================

/// Parse a template source string into an AST.
///
/// The template is read by the verified core (`natsuzora-core`); this builds the
/// AST with locations from what it read. If the template does not parse, the
/// error says where and why.
pub fn parse(source: &str) -> Result<Template, ParseError> {
    build::parse(source)
}

// ============================================================================
// Include Loader
// ============================================================================

/// Error type for include loading operations.
pub type LoaderError = Box<dyn Error + Send + Sync>;

/// Trait for loading included templates.
pub trait IncludeLoader {
    /// Load a template by name.
    fn load(&mut self, name: &str) -> Result<Template, LoaderError>;
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_simple_text() {
        let template = parse("Hello, World!").unwrap();
        assert_eq!(template.nodes().len(), 1);
        match &template.nodes()[0] {
            AstNode::Text(t) => assert_eq!(t.content, "Hello, World!"),
            _ => panic!("expected text node"),
        }
    }

    #[test]
    fn parse_variable_with_location() {
        let template = parse("Hello, {[ user.name ]}!").unwrap();
        assert_eq!(template.nodes().len(), 3);
        match &template.nodes()[1] {
            AstNode::Variable(v) => {
                assert_eq!(v.path.segments(), &["user", "name"]);
                assert_eq!(v.location.line, 1);
                // Location points to the first identifier (after {[ and whitespace)
                assert_eq!(v.location.column, 11);
            }
            _ => panic!("expected variable node"),
        }
    }

    /// Columns count characters, not bytes (spec section 6.1).
    #[test]
    fn locations_count_characters() {
        let template = parse("日本語{[ x ]}").unwrap();
        match &template.nodes()[1] {
            AstNode::Variable(v) => assert_eq!((v.location.line, v.location.column), (1, 7)),
            _ => panic!("expected variable node"),
        }
        let err = parse("あい\nう{[ 日 ]}").unwrap_err().to_string();
        assert!(err.contains("line 2, column 5"), "{err}");
        let err = parse("かな{[{]}{[#each xs as x]}{[ x ]}")
            .unwrap_err()
            .to_string();
        // The block that is never closed is reported where it is opened.
        assert!(err.contains("line 1, column 11"), "{err}");
        assert!(err.contains("never closed"), "{err}");
    }

    #[test]
    fn parse_variable_with_modifier() {
        let template = parse("{[ name? ]}").unwrap();
        match &template.nodes()[0] {
            AstNode::Variable(v) => {
                assert_eq!(v.modifier, Modifier::Nullable);
            }
            _ => panic!("expected variable node"),
        }

        let template = parse("{[ name! ]}").unwrap();
        match &template.nodes()[0] {
            AstNode::Variable(v) => {
                assert_eq!(v.modifier, Modifier::Required);
            }
            _ => panic!("expected variable node"),
        }
    }

    #[test]
    fn parse_if_block_with_else() {
        let template = parse("{[#if show]}yes{[#else]}no{[/if]}").unwrap();
        assert_eq!(template.nodes().len(), 1);
        match &template.nodes()[0] {
            AstNode::If(block) => {
                assert_eq!(block.condition.segments(), &["show"]);
                assert_eq!(block.then_branch.len(), 1);
                assert!(block.else_branch.is_some());
            }
            _ => panic!("expected if block"),
        }
    }

    #[test]
    fn parse_each_block() {
        let template = parse("{[#each items as item]}{[ item.name ]}{[/each]}").unwrap();
        match &template.nodes()[0] {
            AstNode::Each(block) => {
                assert_eq!(block.collection.segments(), &["items"]);
                assert_eq!(block.item_ident, "item");
                assert_eq!(block.body.len(), 1);
            }
            _ => panic!("expected each block"),
        }
    }

    #[test]
    fn parse_include() {
        let template = parse("{[!include /shared/header title=page.title]}").unwrap();
        match &template.nodes()[0] {
            AstNode::Include(inc) => {
                assert_eq!(inc.name, "/shared/header");
                assert_eq!(inc.args.len(), 1);
                assert_eq!(inc.args[0].name, "title");
                assert_eq!(inc.args[0].value.segments(), &["page", "title"]);
            }
            _ => panic!("expected include node"),
        }
    }

    #[test]
    fn parse_delimiter_escape() {
        let template = parse("literal: {[{]}").unwrap();
        assert_eq!(template.nodes().len(), 1);
        match &template.nodes()[0] {
            AstNode::Text(t) => assert_eq!(t.content, "literal: {["),
            _ => panic!("expected text node"),
        }
    }

    #[test]
    fn error_location() {
        let result = parse("{[ invalid.. ]}");
        assert!(result.is_err());
    }
}
