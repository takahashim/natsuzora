//! Hand-written lexer for Natsuzora templates.
//!
//! Two-mode state machine:
//! - Text mode: accumulates raw text until `{[` delimiter
//! - Tag mode: tokenizes operators, keywords, identifiers inside `{[` ... `]}`
//!
//! Escape: `{[{]}` → `{[` (processed inline as text)

use super::token::{Token, TokenType};
use super::{Location, ParseError};

/// Tokenize a source string into a sequence of tokens.
pub fn tokenize(source: &str) -> Result<Vec<Token>, ParseError> {
    let mut lexer = Lexer::new(source);
    lexer.tokenize()
}

struct Lexer<'a> {
    text: &'a str,
    source: &'a [u8],
    pos: usize,
    line: usize,
    col: usize,
    in_tag: bool,
}

impl<'a> Lexer<'a> {
    const TAG_OPEN: &'static [u8] = b"{[";
    const TAG_OPEN_ESCAPE: &'static [u8] = b"{[{]}";

    fn new(source: &'a str) -> Self {
        Self {
            text: source,
            source: source.as_bytes(),
            pos: 0,
            line: 1,
            col: 1,
            in_tag: false,
        }
    }

    fn tokenize(&mut self) -> Result<Vec<Token>, ParseError> {
        let mut tokens = Vec::new();

        while self.pos < self.source.len() {
            if self.in_tag {
                self.tokenize_tag(&mut tokens)?;
            } else {
                self.tokenize_text(&mut tokens);
            }
        }

        // `{[` with nothing after it leaves no token behind: the tag is
        // unclosed (spec section 6).
        if self.in_tag && self.source.ends_with(Self::TAG_OPEN) {
            return Err(ParseError::syntax(
                "Unclosed tag",
                Location::new(self.line, self.col, self.pos),
            ));
        }

        // Add EOF token
        let eof_loc = Location::new(self.line, self.col, self.pos);
        tokens.push(Token::new(TokenType::Eof, "", eof_loc));

        Ok(tokens)
    }

    /// Tokenize text mode: accumulate text until `{[` delimiter.
    ///
    /// Reads the source as UTF-8 (advancing one full char at a time) so that
    /// multi-byte characters (e.g. Japanese) are preserved verbatim instead of
    /// being split into Latin-1 bytes.
    fn tokenize_text(&mut self, tokens: &mut Vec<Token>) {
        let start_loc = Location::new(self.line, self.col, self.pos);
        let mut text = String::new();
        let mut chunk_start = self.pos;

        while self.pos < self.source.len() {
            if self.looking_at(Self::TAG_OPEN) {
                // Check for escape sequence: {[{]} → literal "{["
                if self.looking_at(Self::TAG_OPEN_ESCAPE) {
                    // Flush chunk before the escape
                    if chunk_start < self.pos {
                        let slice = std::str::from_utf8(&self.source[chunk_start..self.pos])
                            .expect("source must be valid UTF-8");
                        text.push_str(slice);
                    }
                    text.push_str("{[");
                    self.advance_n(Self::TAG_OPEN_ESCAPE.len());
                    chunk_start = self.pos;
                    continue;
                }

                // Real tag open delimiter: leave it for tokenize_tag to consume.
                break;
            }

            self.advance_char();
        }

        // Flush the final chunk (covers either pre-tag text or all-text).
        if chunk_start < self.pos {
            let slice = std::str::from_utf8(&self.source[chunk_start..self.pos])
                .expect("source must be valid UTF-8");
            text.push_str(slice);
        }

        if !text.is_empty() {
            tokens.push(Token::new(TokenType::Text, text, start_loc));
        }

        // Enter tag mode if we found {[
        if self.looking_at(Self::TAG_OPEN) {
            self.advance_n(Self::TAG_OPEN.len()); // skip {[
            self.in_tag = true;
        }
    }

    /// Tokenize tag mode: operators, keywords, identifiers.
    fn tokenize_tag(&mut self, tokens: &mut Vec<Token>) -> Result<(), ParseError> {
        // Skip nothing — we process one token at a time
        if self.pos >= self.source.len() {
            return Ok(());
        }

        let loc = Location::new(self.line, self.col, self.pos);
        let ch = self.source[self.pos];

        match ch {
            // Closing delimiter ]}
            b']' if self.looking_at_token(TokenType::Close) => {
                self.emit_fixed(tokens, TokenType::Close, loc);
                self.in_tag = false;
            }

            b'%' => {
                self.emit_fixed(tokens, TokenType::Percent, loc);
                self.scan_comment_rest(tokens);
            }

            b'-' => {
                self.emit_fixed(tokens, TokenType::Dash, loc);
            }

            b'#' => {
                self.emit_fixed(tokens, TokenType::Hash, loc);
            }

            b'/' => {
                self.emit_fixed(tokens, TokenType::Slash, loc);
            }

            b'!' => {
                self.tokenize_bang(tokens, loc);
            }

            b'.' => {
                self.emit_fixed(tokens, TokenType::Dot, loc);
            }

            b',' => {
                self.emit_fixed(tokens, TokenType::Comma, loc);
            }

            b'=' => {
                self.emit_fixed(tokens, TokenType::Equal, loc);
            }

            b'?' => {
                self.emit_fixed(tokens, TokenType::Question, loc);
            }

            // Whitespace
            b' ' | b'\t' | b'\r' | b'\n' => {
                let start = self.pos;
                while self.pos < self.source.len() {
                    match self.source[self.pos] {
                        b' ' | b'\t' | b'\r' | b'\n' => self.advance_one(),
                        _ => break,
                    }
                }
                let ws_text = std::str::from_utf8(&self.source[start..self.pos]).unwrap_or(" ");
                tokens.push(Token::new(TokenType::Whitespace, ws_text, loc));
            }

            // Identifier or keyword
            b'A'..=b'Z' | b'a'..=b'z' => {
                let start = self.pos;
                while self.pos < self.source.len() && self.is_ident_continue_at(self.pos) {
                    self.advance_one();
                }
                let ident = std::str::from_utf8(&self.source[start..self.pos]).unwrap_or("");
                let token_type = match ident {
                    "if" => TokenType::KwIf,
                    "unless" => TokenType::KwUnless,
                    "else" => TokenType::KwElse,
                    "each" => TokenType::KwEach,
                    "as" => TokenType::KwAs,
                    _ => TokenType::Ident,
                };
                tokens.push(Token::new(token_type, ident, loc));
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

    /// Check whether current position starts with the given fixed token literal.
    fn looking_at_token(&self, token_type: TokenType) -> bool {
        self.looking_at(Self::token_literal(token_type).as_bytes())
    }

    /// Emit a token with fixed literal text and advance by its byte length.
    fn emit_fixed(&mut self, tokens: &mut Vec<Token>, token_type: TokenType, loc: Location) {
        let literal = Self::token_literal(token_type);
        tokens.push(Token::new(token_type, literal, loc));
        self.advance_n(literal.len());
    }

    /// Tokenize `!`, `!unsecure`, `!include` using longest keyword match.
    fn tokenize_bang(&mut self, tokens: &mut Vec<Token>, loc: Location) {
        for token_type in [TokenType::BangUnsecure, TokenType::BangInclude] {
            let literal = Self::token_literal(token_type);
            if self.looking_at(literal.as_bytes())
                && !self.is_ident_continue_at(self.pos + literal.len())
            {
                self.emit_fixed(tokens, token_type, loc);
                return;
            }
        }
        self.emit_fixed(tokens, TokenType::Exclamation, loc);
    }

    /// Raw-scan a comment body after `%` up to the first `]}` (spec
    /// 4.5.4): the content is not tokenized, so any characters
    /// (including `{[` and newlines) are allowed. A `-` immediately
    /// before `]}` is the right-trim flag and becomes a Dash token; the
    /// content itself produces no tokens. On EOF the tag stays open and
    /// the token processor reports the unclosed comment at the Percent
    /// location.
    fn scan_comment_rest(&mut self, tokens: &mut Vec<Token>) {
        while self.pos < self.source.len() {
            if self.looking_at(b"-]}") {
                let loc = Location::new(self.line, self.col, self.pos);
                self.emit_fixed(tokens, TokenType::Dash, loc);
                continue; // the next iteration emits Close
            }
            if self.looking_at_token(TokenType::Close) {
                let loc = Location::new(self.line, self.col, self.pos);
                self.emit_fixed(tokens, TokenType::Close, loc);
                self.in_tag = false;
                return;
            }
            self.advance_char();
        }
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

    #[test]
    fn test_dash_whitespace_control() {
        let tokens = tokenize("{[- name -]}").unwrap();
        assert!(types(&tokens).contains(&TokenType::Dash));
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
    fn test_comment() {
        let tokens = tokenize("{[% this is a comment ]}").unwrap();
        assert_eq!(
            types(&tokens),
            vec![TokenType::Percent, TokenType::Close, TokenType::Eof]
        );
    }

    #[test]
    fn test_comment_with_special_characters() {
        let tokens = tokenize("{[% <a>, \"b\": {c.d} ]}").unwrap();
        assert_eq!(
            types(&tokens),
            vec![TokenType::Percent, TokenType::Close, TokenType::Eof]
        );
    }

    #[test]
    fn test_comment_with_right_trim() {
        let tokens = tokenize("{[%a<8-]}").unwrap();
        assert_eq!(
            types(&tokens),
            vec![
                TokenType::Percent,
                TokenType::Dash,
                TokenType::Close,
                TokenType::Eof,
            ]
        );
    }

    #[test]
    fn test_empty_comment_with_trim_dash() {
        let tokens = tokenize("{[%-]}").unwrap();
        assert_eq!(
            types(&tokens),
            vec![
                TokenType::Percent,
                TokenType::Dash,
                TokenType::Close,
                TokenType::Eof,
            ]
        );
    }

    #[test]
    fn test_double_dash_comment() {
        // First dash is content, second is the right-trim flag.
        let tokens = tokenize("{[%--]}").unwrap();
        assert_eq!(
            types(&tokens),
            vec![
                TokenType::Percent,
                TokenType::Dash,
                TokenType::Close,
                TokenType::Eof,
            ]
        );
    }

    #[test]
    fn test_empty_comment() {
        let tokens = tokenize("{[%]}").unwrap();
        assert_eq!(
            types(&tokens),
            vec![TokenType::Percent, TokenType::Close, TokenType::Eof]
        );
    }

    #[test]
    fn test_comment_content_with_brackets() {
        let tokens = tokenize("{[%a]b]}").unwrap();
        assert_eq!(
            types(&tokens),
            vec![TokenType::Percent, TokenType::Close, TokenType::Eof]
        );

        // Content ending with a lone `]` is valid.
        let tokens = tokenize("{[%a]]}").unwrap();
        assert_eq!(
            types(&tokens),
            vec![TokenType::Percent, TokenType::Close, TokenType::Eof]
        );
    }

    #[test]
    fn test_comment_terminates_at_first_close() {
        let tokens = tokenize("{[% a ]} b ]}").unwrap();
        assert_eq!(
            types(&tokens),
            vec![
                TokenType::Percent,
                TokenType::Close,
                TokenType::Text,
                TokenType::Eof,
            ]
        );
        assert_eq!(tokens[2].value, " b ]}");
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

    #[test]
    fn test_unclosed_comment_emits_percent_only() {
        // The lexer leaves the comment unclosed; the token processor
        // reports the error.
        let tokens = tokenize("{[% a<b").unwrap();
        assert_eq!(types(&tokens), vec![TokenType::Percent, TokenType::Eof]);
    }
}
