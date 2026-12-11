//! Hand-written lexer for Natsuzora templates.
//!
//! One pass over the source produces the tokens the parser reads:
//! - Text outside tags, with the delimiter escape `{[{]}` read as `{[`.
//! - The tokens inside a tag, up to and including `]}`.
//!
//! Whitespace control and comments are handled here too, so the parser
//! never sees them (spec 4.3, 4.5.4; `Spec/Trim.lean`):
//! - `-]}` right-trims the next text, wherever it is: the flag carries
//!   over tags until a text appears, and that text uses it up.
//! - `{[-` left-trims the last text output so far, across tags and across
//!   texts a right trim emptied (those are not output).
//! - A comment `{[% ... ]}` produces no token; its `-` flags still apply.
//!
//! A `-` is a trim flag only right after `{[` or right before `]}`;
//! anywhere else in a tag it is a syntax error.

use super::token::{Token, TokenType};
use super::trim;
use super::{Location, ParseError};

/// Tokenize a source string into a sequence of tokens.
pub fn tokenize(source: &str) -> Result<Vec<Token>, ParseError> {
    Lexer::new(source).run()
}

struct Lexer<'a> {
    text: &'a str,
    source: &'a [u8],
    pos: usize,
    line: usize,
    col: usize,
    tokens: Vec<Token>,
    /// A `-]}` has not yet met the text it trims.
    right_trim_pending: bool,
}

impl<'a> Lexer<'a> {
    const TAG_OPEN: &'static [u8] = b"{[";
    const TAG_OPEN_ESCAPE: &'static [u8] = b"{[{]}";
    const TAG_CLOSE: &'static [u8] = b"]}";

    fn new(source: &'a str) -> Self {
        Self {
            text: source,
            source: source.as_bytes(),
            pos: 0,
            line: 1,
            col: 1,
            tokens: Vec::new(),
            right_trim_pending: false,
        }
    }

    fn location(&self) -> Location {
        Location::new(self.line, self.col, self.pos)
    }

    fn run(mut self) -> Result<Vec<Token>, ParseError> {
        while self.pos < self.source.len() {
            self.scan_text();
            if self.pos < self.source.len() {
                self.scan_tag()?;
            }
        }
        let eof = self.location();
        self.tokens.push(Token::new(TokenType::Eof, "", eof));
        Ok(self.tokens)
    }

    /// Text up to the next tag open, or to the end. Stops at the `{[` of a
    /// tag without consuming it.
    fn scan_text(&mut self) {
        let start = self.location();
        let mut text = String::new();
        let mut chunk_start = self.pos;

        while self.pos < self.source.len() {
            if self.looking_at(Self::TAG_OPEN_ESCAPE) {
                text.push_str(&self.text[chunk_start..self.pos]);
                text.push_str("{[");
                self.advance_n(Self::TAG_OPEN_ESCAPE.len());
                chunk_start = self.pos;
            } else if self.looking_at(Self::TAG_OPEN) {
                break;
            } else {
                self.advance_char();
            }
        }
        text.push_str(&self.text[chunk_start..self.pos]);

        if text.is_empty() {
            return;
        }
        if std::mem::take(&mut self.right_trim_pending) {
            text = trim::right(&text).to_string();
            if text.is_empty() {
                return;
            }
        }
        self.tokens.push(Token::new(TokenType::Text, text, start));
    }

    /// A tag, from its `{[` through its `]}`.
    fn scan_tag(&mut self) -> Result<(), ParseError> {
        let open = self.location();
        self.advance_n(Self::TAG_OPEN.len());

        if self.looking_at(b"-") {
            self.advance_one();
            if let Some(last) = self
                .tokens
                .iter_mut()
                .rev()
                .find(|t| t.token_type == TokenType::Text)
            {
                trim::left(&mut last.value);
            }
        }

        if self.looking_at(b"%") {
            return self.scan_comment();
        }

        loop {
            if self.pos >= self.source.len() {
                return Err(ParseError::syntax("Unclosed tag", open));
            }
            if self.looking_at(b"-]}") {
                self.advance_one();
                self.right_trim_pending = true;
            }
            if self.looking_at(Self::TAG_CLOSE) {
                let loc = self.location();
                self.emit_fixed(TokenType::Close, loc);
                return Ok(());
            }
            self.scan_tag_token()?;
        }
    }

    /// A comment (spec 4.5.4), at its `%`: the content runs to the first
    /// `]}` and is not tokenized. A `-` right before that `]}` is the
    /// right-trim flag.
    fn scan_comment(&mut self) -> Result<(), ParseError> {
        let percent = self.location();
        let Some(len) = self.source[self.pos..]
            .windows(Self::TAG_CLOSE.len())
            .position(|w| w == Self::TAG_CLOSE)
        else {
            return Err(ParseError::syntax("Unclosed comment", percent));
        };
        let close = self.pos + len;
        // The `%` is at self.pos, so a `-` before `]}` is never the `%`.
        if len > 1 && self.source[close - 1] == b'-' {
            self.right_trim_pending = true;
        }
        while self.pos < close {
            self.advance_char();
        }
        self.advance_n(Self::TAG_CLOSE.len());
        Ok(())
    }

    /// One token inside a tag.
    fn scan_tag_token(&mut self) -> Result<(), ParseError> {
        let loc = self.location();
        match self.source[self.pos] {
            b'#' => self.emit_fixed(TokenType::Hash, loc),
            b'/' => self.emit_fixed(TokenType::Slash, loc),
            b'!' => self.scan_bang(loc),
            b'.' => self.emit_fixed(TokenType::Dot, loc),
            b',' => self.emit_fixed(TokenType::Comma, loc),
            b'=' => self.emit_fixed(TokenType::Equal, loc),
            b'?' => self.emit_fixed(TokenType::Question, loc),

            b' ' | b'\t' | b'\r' | b'\n' => {
                let start = self.pos;
                while self.pos < self.source.len()
                    && matches!(self.source[self.pos], b' ' | b'\t' | b'\r' | b'\n')
                {
                    self.advance_one();
                }
                let ws = &self.text[start..self.pos];
                self.tokens.push(Token::new(TokenType::Whitespace, ws, loc));
            }

            b'A'..=b'Z' | b'a'..=b'z' => {
                let start = self.pos;
                while self.is_ident_continue_at(self.pos) {
                    self.advance_one();
                }
                let ident = &self.text[start..self.pos];
                let token_type = match ident {
                    "if" => TokenType::KwIf,
                    "unless" => TokenType::KwUnless,
                    "else" => TokenType::KwElse,
                    "each" => TokenType::KwEach,
                    "as" => TokenType::KwAs,
                    _ => TokenType::Ident,
                };
                self.tokens.push(Token::new(token_type, ident, loc));
            }

            _ => {
                return Err(ParseError::syntax(
                    format!("Unexpected character: '{}'", self.char_at_pos()),
                    loc,
                ));
            }
        }
        Ok(())
    }

    /// Check if the source at current position starts with the given bytes.
    fn looking_at(&self, pattern: &[u8]) -> bool {
        self.source[self.pos..].starts_with(pattern)
    }

    /// Return the fixed literal for a token type.
    fn token_literal(token_type: TokenType) -> &'static str {
        token_type
            .literal()
            .expect("token type must have a fixed literal")
    }

    /// Emit a token with fixed literal text and advance by its byte length.
    fn emit_fixed(&mut self, token_type: TokenType, loc: Location) {
        let literal = Self::token_literal(token_type);
        self.tokens.push(Token::new(token_type, literal, loc));
        self.advance_n(literal.len());
    }

    /// Tokenize `!`, `!unsecure`, `!include` using longest keyword match.
    fn scan_bang(&mut self, loc: Location) {
        for token_type in [TokenType::BangUnsecure, TokenType::BangInclude] {
            let literal = Self::token_literal(token_type);
            if self.looking_at(literal.as_bytes())
                && !self.is_ident_continue_at(self.pos + literal.len())
            {
                self.emit_fixed(token_type, loc);
                return;
            }
        }
        self.emit_fixed(TokenType::Exclamation, loc);
    }

    /// Check if byte at given position is a valid identifier continuation character.
    fn is_ident_continue_at(&self, pos: usize) -> bool {
        if pos >= self.source.len() {
            return false;
        }
        matches!(self.source[pos], b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'_')
    }

    /// The character at the current position, for an error message.
    fn char_at_pos(&self) -> String {
        match self
            .text
            .get(self.pos..)
            .and_then(|rest| rest.chars().next())
        {
            Some(c) => c.to_string(),
            None => format!("\\x{:02X}", self.source[self.pos]),
        }
    }

    /// Advance position by one byte, updating line/column tracking.
    ///
    /// Intended for ASCII-only paths (tag mode where all tokens are ASCII).
    /// For text mode that may contain multi-byte UTF-8, use `advance_char`.
    fn advance_one(&mut self) {
        if self.pos < self.source.len() {
            if self.source[self.pos] == b'\n' {
                self.line += 1;
                self.col = 1;
            } else {
                self.col += 1;
            }
            self.pos += 1;
        }
    }

    /// Advance position by n bytes, updating line/column tracking.
    fn advance_n(&mut self, n: usize) {
        for _ in 0..n {
            self.advance_one();
        }
    }

    /// Advance position by one full UTF-8 character (1-4 bytes).
    /// Increments column by 1 regardless of byte length.
    fn advance_char(&mut self) {
        if self.pos >= self.source.len() {
            return;
        }
        let first = self.source[self.pos];
        let byte_len = match first {
            0x00..=0x7F => 1,
            0xC2..=0xDF => 2,
            0xE0..=0xEF => 3,
            0xF0..=0xF4 => 4,
            // Invalid lead byte: advance by 1 byte to make progress;
            // upstream guarantees source is valid UTF-8 so this shouldn't trigger.
            _ => 1,
        };

        if first == b'\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        self.pos += byte_len.min(self.source.len() - self.pos);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn types(tokens: &[Token]) -> Vec<TokenType> {
        tokens.iter().map(|t| t.token_type).collect()
    }

    #[test]
    fn test_plain_text() {
        let tokens = tokenize("Hello, World!").unwrap();
        assert_eq!(types(&tokens), vec![TokenType::Text, TokenType::Eof]);
        assert_eq!(tokens[0].value, "Hello, World!");
    }

    #[test]
    fn test_variable() {
        let tokens = tokenize("{[ name ]}").unwrap();
        assert_eq!(
            types(&tokens),
            vec![
                TokenType::Whitespace,
                TokenType::Ident,
                TokenType::Whitespace,
                TokenType::Close,
                TokenType::Eof,
            ]
        );
        assert_eq!(tokens[1].value, "name");
    }

    #[test]
    fn test_escape_sequence() {
        let tokens = tokenize("a{[{]}b").unwrap();
        assert_eq!(types(&tokens), vec![TokenType::Text, TokenType::Eof]);
        assert_eq!(tokens[0].value, "a{[b");
    }

    #[test]
    fn test_keywords() {
        let tokens = tokenize("{[#if x]}y{[/if]}").unwrap();
        let tt: Vec<_> = types(&tokens);
        assert!(tt.contains(&TokenType::Hash));
        assert!(tt.contains(&TokenType::KwIf));
    }

    fn texts(source: &str) -> Vec<String> {
        tokenize(source)
            .unwrap()
            .into_iter()
            .filter(|t| t.token_type == TokenType::Text)
            .map(|t| t.value)
            .collect()
    }

    fn error(source: &str) -> String {
        tokenize(source).unwrap_err().message
    }

    #[test]
    fn test_trim_flags_produce_no_tokens() {
        let tokens = tokenize("{[- name -]}").unwrap();
        assert_eq!(
            types(&tokens),
            vec![
                TokenType::Whitespace,
                TokenType::Ident,
                TokenType::Whitespace,
                TokenType::Close,
                TokenType::Eof,
            ]
        );
    }

    #[test]
    fn test_left_trim() {
        assert_eq!(texts("a\n  {[- x ]}"), vec!["a\n"]);
        assert_eq!(texts("a  {[- x ]}"), vec!["a  "]);
        // Across a tag, to the last text output.
        assert_eq!(texts("a\n  {[ x ]}{[- y ]}"), vec!["a\n"]);
    }

    #[test]
    fn test_right_trim() {
        assert_eq!(texts("{[ x -]}  \nb"), vec!["b"]);
        assert_eq!(texts("{[ x -]}  b"), vec!["  b"]);
        // Carried over a tag to the next text.
        assert_eq!(texts("{[ x -]}{[ y ]}\nb"), vec!["b"]);
    }

    #[test]
    fn test_left_trim_skips_text_emptied_by_right_trim() {
        // The text between the tags is emptied by `-]}`, so `{[-` trims "a\n  ".
        assert_eq!(texts("a\n  {[ x -]}  {[- y ]}"), vec!["a\n"]);
    }

    #[test]
    fn test_stray_dash_is_an_error() {
        for source in ["{[ a- ]}", "{[-- a ]}", "{[ - a ]}", "{[ a - ]}"] {
            assert_eq!(error(source), "Unexpected character: '-'", "{source}");
        }
        assert!(tokenize("{[--]}").is_ok());
    }

    #[test]
    fn test_unclosed() {
        assert_eq!(error("a{["), "Unclosed tag");
        assert_eq!(error("{[- x"), "Unclosed tag");
        assert_eq!(error("{[% a<b"), "Unclosed comment");
        assert_eq!(error("{[-% a"), "Unclosed comment");
    }

    #[test]
    fn test_bang_unsecure() {
        let tokens = tokenize("{[!unsecure html]}").unwrap();
        assert!(types(&tokens).contains(&TokenType::BangUnsecure));
    }

    #[test]
    fn test_bang_include() {
        let tokens = tokenize("{[!include /path]}").unwrap();
        assert!(types(&tokens).contains(&TokenType::BangInclude));
    }

    #[test]
    fn test_comments_produce_no_tokens() {
        for source in [
            "{[% this is a comment ]}",
            "{[% <a>, \"b\": {c.d} ]}",
            "{[%]}",
            "{[%-]}",
            "{[%a]b]}",
            "{[%a]]}",
            "{[-%a-]}",
        ] {
            assert_eq!(
                types(&tokenize(source).unwrap()),
                vec![TokenType::Eof],
                "{source}"
            );
        }
    }

    #[test]
    fn test_comment_right_trim() {
        assert_eq!(texts("{[%a<8-]}\nb"), vec!["b"]);
        // The first dash is content, the second the right-trim flag.
        assert_eq!(texts("{[%--]}\nb"), vec!["b"]);
        assert_eq!(texts("{[%a]}\nb"), vec!["\nb"]);
        assert_eq!(texts("a\n {[-% c ]}"), vec!["a\n"]);
    }

    #[test]
    fn test_comment_terminates_at_first_close() {
        assert_eq!(texts("{[% a ]} b ]}"), vec![" b ]}"]);
    }

    #[test]
    fn test_multiline_comment_location_tracking() {
        let tokens = tokenize("{[% <x>\n{y} ]}{[ a ]}").unwrap();
        // The token after the multi-line comment must be on line 2.
        let ident = tokens
            .iter()
            .find(|t| t.token_type == TokenType::Ident)
            .unwrap();
        assert_eq!(ident.location.line, 2);
    }
}
