//! What a trim removes from a text (spec 4.3; `Spec/Trim.lean`,
//! `RightTrimSpec` and `LeftTrimSpec`). Which text a trim applies to is
//! decided by the lexer.

/// Spaces and tabs: the only blanks a trim removes besides one line break.
fn is_blank(c: char) -> bool {
    c == ' ' || c == '\t'
}

/// Right trim (`-]}`, spec 4.3.2): skip leading spaces and tabs; if a line
/// break (`\n`, `\r\n` or `\r`) follows, remove up to and including it. If
/// the text is only spaces and tabs, it becomes empty. Otherwise nothing is
/// removed.
pub fn right(text: &str) -> &str {
    let rest = text.trim_start_matches(is_blank);
    if rest.is_empty() {
        return rest;
    }
    rest.strip_prefix("\r\n")
        .or_else(|| rest.strip_prefix('\n'))
        .or_else(|| rest.strip_prefix('\r'))
        .unwrap_or(text)
}

/// Left trim (`{[-`, spec 4.3.1): if the text after its last line break
/// (`\n` or `\r`; the whole text if it has none) is only spaces and tabs,
/// remove that part.
pub fn left(text: &mut String) {
    let line_start = text.rfind(['\n', '\r']).map_or(0, |i| i + 1);
    if text[line_start..].chars().all(is_blank) {
        text.truncate(line_start);
    }
}

