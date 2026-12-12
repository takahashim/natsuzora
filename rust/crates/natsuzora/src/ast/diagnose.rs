//! Explaining why a template does not parse: where, and what is wrong.
//!
//! The verified core says that a template does not parse, and where: a `{[`
//! that is never closed, or the number of the item that does not read or does
//! not fit the blocks before it. This reads that one tag again, only to say
//! why. What is accepted is never decided here; if the tag turns out to read
//! after all, the message says the tag is invalid and nothing more.

use super::build::Places;
use super::{is_reserved_word, ParseError};
use natsuzora_core::tag::{parse_tag_exec, ETag};
use natsuzora_core::trim::Item;

fn is_ws(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

fn is_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic()
}

fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

fn describe_char(c: char) -> String {
    format!("'{c}'")
}

/// A `{[` at this character is never closed.
pub(super) fn unclosed(cs: &[char], open: usize) -> ParseError {
    let places = Places::new(cs);
    let mut i = open + 2;
    if cs.get(i) == Some(&'-') {
        i += 1;
    }
    if cs.get(i) == Some(&'%') {
        return ParseError::syntax(
            "Unclosed comment: no closing ']}' after '{[%'",
            places.get(i),
        );
    }
    // The old lexer read the tag token by token, so a character that cannot
    // be in a tag was reported before the missing `]}`.
    while i < cs.len() {
        let c = cs[i];
        if is_ws(c) || "#/!.,=?".contains(c) {
            i += 1;
        } else if is_ident_start(c) {
            while i < cs.len() && is_ident_char(cs[i]) {
                i += 1;
            }
        } else {
            return ParseError::syntax(
                format!("Unexpected character {} in a tag", describe_char(c)),
                places.get(i),
            );
        }
    }
    ParseError::syntax("Unclosed tag: no closing ']}'", places.get(open))
}

/// An open block, for explaining a mismatch.
struct Open {
    word: &'static str,
    /// The character where its keyword is.
    at: usize,
    has_else: bool,
}

/// Where the `if`, `unless` or `each` of an opening tag is.
fn keyword_at(cs: &[char], pos: usize, inner: &[char]) -> usize {
    let start = inside_start(cs, pos);
    let mut i = 1;
    while i < inner.len() && is_ws(inner[i]) {
        i += 1;
    }
    start + i
}

/// Where the inside of the tag at `pos` starts: after `{[` and a `-`.
fn inside_start(cs: &[char], pos: usize) -> usize {
    pos + 2 + usize::from(cs.get(pos + 2) == Some(&'-'))
}

/// The tag that is the item with this number does not read or does not fit
/// the blocks before it (the number of the items: blocks are still open).
pub(super) fn item(cs: &[char], items: &[Item], index: usize) -> ParseError {
    let places = Places::new(cs);
    // The blocks that are open before the item.
    let mut open: Vec<Open> = Vec::new();
    for it in items.iter().take(index) {
        let Item::Tag(inner, pos) = it else { continue };
        match parse_tag_exec(inner) {
            Some(ETag::IfOpen(_)) => open.push(Open {
                word: "if",
                at: keyword_at(cs, *pos, inner),
                has_else: false,
            }),
            Some(ETag::UnlessOpen(_)) => open.push(Open {
                word: "unless",
                at: keyword_at(cs, *pos, inner),
                has_else: false,
            }),
            Some(ETag::EachOpen(..)) => open.push(Open {
                word: "each",
                at: keyword_at(cs, *pos, inner),
                has_else: false,
            }),
            Some(ETag::ElseTag) => {
                if let Some(top) = open.last_mut() {
                    top.has_else = true;
                }
            }
            Some(ETag::IfClose | ETag::UnlessClose | ETag::EachClose) => {
                open.pop();
            }
            _ => {}
        }
    }

    let Some(Item::Tag(inner, pos)) = items.get(index) else {
        return match open.last() {
            Some(top) => ParseError::syntax(
                format!(
                    "'{{[#{}]}}' block is never closed: expected '{{[/{}]}}'",
                    top.word, top.word
                ),
                places.get(top.at),
            ),
            None => ParseError::syntax("Invalid template", places.get(0)),
        };
    };
    let start = inside_start(cs, *pos);
    let at = |rel: usize| places.get(start + rel);
    let first = {
        let mut i = 0;
        while i < inner.len() && is_ws(inner[i]) {
            i += 1;
        }
        i
    };

    let Some(tag) = parse_tag_exec(inner) else {
        return explain_tag(cs, &places, inner, start, *pos);
    };
    match tag {
        ETag::ElseTag => {
            let word = at(keyword_after_hash(inner));
            match open.last() {
                None => ParseError::syntax("'{[#else]}' without a matching '{[#if]}'", word),
                Some(top) if top.word != "if" => ParseError::syntax(
                    format!(
                        "'{{[#else]}}' cannot be in a '{{[#{}]}}' block ({})",
                        top.word,
                        describe_open(Some(top), &places)
                    ),
                    word,
                ),
                Some(top) => ParseError::syntax(
                    format!(
                        "a second '{{[#else]}}' in the same '{{[#if]}}' block ({})",
                        describe_open(Some(top), &places)
                    ),
                    word,
                ),
            }
        }
        ETag::IfClose | ETag::UnlessClose | ETag::EachClose => {
            let closes = match tag {
                ETag::IfClose => "if",
                ETag::UnlessClose => "unless",
                _ => "each",
            };
            let slash = at(first);
            match open.last() {
                None => ParseError::syntax(
                    format!("'{{[/{closes}]}}' without a matching '{{[#{closes}]}}'"),
                    slash,
                ),
                Some(top) => ParseError::syntax(
                    format!(
                        "'{{[/{closes}]}}' does not match the open '{{[#{}]}}' block ({})",
                        top.word,
                        describe_open(Some(top), &places)
                    ),
                    slash,
                ),
            }
        }
        _ => ParseError::syntax("Invalid tag", at(first)),
    }
}

fn describe_open(open: Option<&Open>, places: &Places) -> String {
    match open {
        Some(top) => {
            let l = places.get(top.at);
            format!("opened at line {}, column {}", l.line, l.column)
        }
        None => String::new(),
    }
}

/// Where the word after a `#` is.
fn keyword_after_hash(inner: &[char]) -> usize {
    let mut i = 1;
    while i < inner.len() && is_ws(inner[i]) {
        i += 1;
    }
    i
}

// ----------------------------------------------------------------------------
// A tag that does not read
// ----------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Hash,
    Slash,
    Unsecure,
    Include,
    Bang,
    Dot,
    Comma,
    Equal,
    Question,
    Ws,
    Ident,
    KwIf,
    KwUnless,
    KwElse,
    KwEach,
    KwAs,
}

struct Tok {
    kind: Kind,
    at: usize,
    len: usize,
}

/// The problem found: where (a character of the inside; its length for the
/// end), and what.
struct Problem {
    at: usize,
    message: String,
    reserved: Option<String>,
}

fn tokenize(inner: &[char]) -> Result<Vec<Tok>, Problem> {
    let mut toks = Vec::new();
    let mut i = 0;
    while i < inner.len() {
        let c = inner[i];
        let (kind, len) = match c {
            '#' => (Kind::Hash, 1),
            '/' => (Kind::Slash, 1),
            '.' => (Kind::Dot, 1),
            ',' => (Kind::Comma, 1),
            '=' => (Kind::Equal, 1),
            '?' => (Kind::Question, 1),
            '!' => {
                let word = |w: &str| {
                    let n = w.chars().count();
                    inner.len() >= i + 1 + n
                        && inner[i + 1..i + 1 + n].iter().copied().eq(w.chars())
                        && !inner.get(i + 1 + n).is_some_and(|&c| is_ident_char(c))
                };
                if word("unsecure") {
                    (Kind::Unsecure, 1 + "unsecure".len())
                } else if word("include") {
                    (Kind::Include, 1 + "include".len())
                } else {
                    (Kind::Bang, 1)
                }
            }
            c if is_ws(c) => {
                let mut j = i;
                while j < inner.len() && is_ws(inner[j]) {
                    j += 1;
                }
                (Kind::Ws, j - i)
            }
            c if is_ident_start(c) => {
                let mut j = i;
                while j < inner.len() && is_ident_char(inner[j]) {
                    j += 1;
                }
                let word: String = inner[i..j].iter().collect();
                let kind = match word.as_str() {
                    "if" => Kind::KwIf,
                    "unless" => Kind::KwUnless,
                    "else" => Kind::KwElse,
                    "each" => Kind::KwEach,
                    "as" => Kind::KwAs,
                    _ => Kind::Ident,
                };
                (kind, j - i)
            }
            c => {
                return Err(Problem {
                    at: i,
                    message: format!("Unexpected character {} in a tag", describe_char(c)),
                    reserved: None,
                })
            }
        };
        toks.push(Tok { kind, at: i, len });
        i += len;
    }
    Ok(toks)
}

struct Reader<'a> {
    inner: &'a [char],
    toks: Vec<Tok>,
    pos: usize,
}

impl Reader<'_> {
    fn kind(&self) -> Option<Kind> {
        self.toks.get(self.pos).map(|t| t.kind)
    }

    fn at(&self) -> usize {
        self.toks.get(self.pos).map_or(self.inner.len(), |t| t.at)
    }

    fn text(&self, tok: &Tok) -> String {
        self.inner[tok.at..tok.at + tok.len].iter().collect()
    }

    /// What is here, for a message.
    fn here(&self) -> String {
        match self.toks.get(self.pos) {
            None => "the end of the tag".to_string(),
            Some(t) => match t.kind {
                Kind::Ws => "whitespace".to_string(),
                Kind::Ident => format!("the name '{}'", self.text(t)),
                _ => format!("'{}'", self.text(t)),
            },
        }
    }

    fn problem(&self, expected: &str) -> Problem {
        Problem {
            at: self.at(),
            message: format!("Expected {expected}, got {}", self.here()),
            reserved: None,
        }
    }

    fn skip_ws(&mut self) {
        while self.kind() == Some(Kind::Ws) {
            self.pos += 1;
        }
    }

    fn require_ws(&mut self) -> Result<(), Problem> {
        if self.kind() == Some(Kind::Ws) {
            self.skip_ws();
            Ok(())
        } else {
            Err(self.problem("whitespace"))
        }
    }

    fn end(&mut self) -> Result<(), Problem> {
        self.skip_ws();
        if self.pos == self.toks.len() {
            Ok(())
        } else {
            Err(self.problem("the end of the tag"))
        }
    }

    /// A name that is not reserved.
    fn ident(&mut self) -> Result<String, Problem> {
        let Some(tok) = self.toks.get(self.pos) else {
            return Err(self.problem("a name"));
        };
        match tok.kind {
            Kind::Ident | Kind::KwIf | Kind::KwUnless | Kind::KwElse | Kind::KwEach | Kind::KwAs => {
                let word = self.text(tok);
                if tok.kind != Kind::Ident || is_reserved_word(&word) {
                    return Err(Problem {
                        at: tok.at,
                        message: format!("reserved word '{word}' cannot be used as a name"),
                        reserved: Some(word),
                    });
                }
                self.pos += 1;
                Ok(word)
            }
            _ => Err(self.problem("a name")),
        }
    }

    fn path(&mut self) -> Result<(), Problem> {
        self.ident()?;
        while self.kind() == Some(Kind::Dot) {
            self.pos += 1;
            self.ident()?;
        }
        Ok(())
    }

    fn block_keyword(&mut self, after: &str) -> Result<Kind, Problem> {
        match self.kind() {
            Some(k @ (Kind::KwIf | Kind::KwUnless | Kind::KwEach)) => {
                self.pos += 1;
                Ok(k)
            }
            _ => Err(self.problem(&format!("'if', 'unless' or 'each' after '{after}'"))),
        }
    }

    fn tag(&mut self) -> Result<(), Problem> {
        if self.kind() == Some(Kind::Ws) {
            // No whitespace between `{[` and one of these.
            let at = self.at();
            let mut p = self.pos;
            while self.toks.get(p).is_some_and(|t| t.kind == Kind::Ws) {
                p += 1;
            }
            if let Some(t) = self.toks.get(p) {
                if matches!(t.kind, Kind::Hash | Kind::Slash | Kind::Unsecure | Kind::Include) {
                    return Err(Problem {
                        at,
                        message: format!(
                            "Whitespace is not allowed between '{{[' and '{}'",
                            self.text(t)
                        ),
                        reserved: None,
                    });
                }
            }
            self.skip_ws();
        }
        match self.kind() {
            Some(Kind::Hash) => {
                self.pos += 1;
                self.skip_ws();
                match self.kind() {
                    Some(Kind::KwElse) => {
                        self.pos += 1;
                        self.end()
                    }
                    _ => match self.block_keyword("#")? {
                        Kind::KwEach => {
                            self.require_ws()?;
                            self.path()?;
                            self.require_ws()?;
                            if self.kind() != Some(Kind::KwAs) {
                                return Err(self.problem("'as'"));
                            }
                            self.pos += 1;
                            self.require_ws()?;
                            self.ident()?;
                            self.end()
                        }
                        _ => {
                            self.require_ws()?;
                            self.path()?;
                            self.end()
                        }
                    },
                }
            }
            Some(Kind::Slash) => {
                self.pos += 1;
                self.skip_ws();
                self.block_keyword("/")?;
                self.end()
            }
            Some(Kind::Unsecure) => {
                self.pos += 1;
                self.require_ws()?;
                self.path()?;
                self.end()
            }
            Some(Kind::Include) => {
                self.pos += 1;
                self.require_ws()?;
                self.include_name()?;
                self.include_args()?;
                self.end()
            }
            _ => {
                self.path()?;
                if matches!(self.kind(), Some(Kind::Question | Kind::Bang)) {
                    self.pos += 1;
                }
                self.end()
            }
        }
    }

    fn include_name(&mut self) -> Result<(), Problem> {
        if self.kind() != Some(Kind::Slash) {
            return Err(Problem {
                at: self.at(),
                message: "An include name must start with '/'".to_string(),
                reserved: None,
            });
        }
        while self.kind() == Some(Kind::Slash) {
            self.pos += 1;
            // A name segment may be a reserved word.
            match self.kind() {
                Some(
                    Kind::Ident | Kind::KwIf | Kind::KwUnless | Kind::KwElse | Kind::KwEach | Kind::KwAs,
                ) => self.pos += 1,
                _ => return Err(self.problem("a name after '/'")),
            }
        }
        Ok(())
    }

    fn include_args(&mut self) -> Result<(), Problem> {
        let mut seen: Vec<String> = Vec::new();
        while self.kind() == Some(Kind::Ws) {
            self.skip_ws();
            if self.kind() != Some(Kind::Ident) {
                break;
            }
            let at = self.at();
            let key = self.ident()?;
            self.skip_ws();
            if self.kind() != Some(Kind::Equal) {
                return Err(self.problem("'='"));
            }
            self.pos += 1;
            self.skip_ws();
            self.path()?;
            if seen.contains(&key) {
                return Err(Problem {
                    at,
                    message: format!("Duplicate include argument '{key}'"),
                    reserved: None,
                });
            }
            seen.push(key);
        }
        Ok(())
    }
}

/// Why the tag with this inside (starting at the character `start`, its `{[`
/// at `pos`) does not read.
fn explain_tag(cs: &[char], places: &Places, inner: &[char], start: usize, pos: usize) -> ParseError {
    // The `]}` that ends the tag, after a `-` if there is one.
    let close = start + inner.len() + usize::from(cs.get(start + inner.len()) == Some(&'-'));
    let located = |rel: usize| {
        if rel >= inner.len() {
            places.get(close)
        } else {
            places.get(start + rel)
        }
    };
    let problem = match tokenize(inner) {
        Err(p) => p,
        Ok(toks) => {
            let mut reader = Reader { inner, toks, pos: 0 };
            match reader.tag() {
                Err(p) => p,
                Ok(()) => {
                    return ParseError::syntax("Invalid tag", places.get(pos));
                }
            }
        }
    };
    let location = located(problem.at);
    match problem.reserved {
        Some(word) => ParseError::reserved_word(&word, location),
        None => ParseError::syntax(problem.message, location),
    }
}
