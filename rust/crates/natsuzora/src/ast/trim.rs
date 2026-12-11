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

#[cfg(test)]
mod tests {
    use super::*;

    fn left_of(text: &str) -> String {
        let mut text = text.to_string();
        left(&mut text);
        text
    }

    #[test]
    fn test_right() {
        assert_eq!(right("  \nhello"), "hello");
        assert_eq!(right(" \t\r\nhello"), "hello");
        assert_eq!(right("\r\rhello"), "\rhello");
        assert_eq!(right("\n  hello"), "  hello");
        assert_eq!(right("   "), "");
        assert_eq!(right(""), "");
        assert_eq!(right("\thello"), "\thello");
        assert_eq!(right("  hello\n"), "  hello\n");
    }

    #[test]
    fn test_left() {
        assert_eq!(left_of("hello\n  "), "hello\n");
        assert_eq!(left_of("hello\r\t"), "hello\r");
        assert_eq!(left_of("  "), "");
        assert_eq!(left_of("hello\n"), "hello\n");
        assert_eq!(left_of("hello  "), "hello  ");
        assert_eq!(left_of("a\n  b "), "a\n  b ");
    }
}
