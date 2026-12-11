//! HTML escaping for template output.

/// Append `input` to `out` with the HTML special characters escaped:
/// `&` `<` `>` `"` `'` (spec 4.4). Runs without them are copied whole.
pub fn escape_into(out: &mut String, input: &str) {
    let mut rest = input;
    while let Some(i) = rest.find(['&', '<', '>', '"', '\'']) {
        out.push_str(&rest[..i]);
        out.push_str(match rest.as_bytes()[i] {
            b'&' => "&amp;",
            b'<' => "&lt;",
            b'>' => "&gt;",
            b'"' => "&quot;",
            _ => "&#39;",
        });
        rest = &rest[i + 1..];
    }
    out.push_str(rest);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn escape(input: &str) -> String {
        let mut out = String::new();
        escape_into(&mut out, input);
        out
    }

    #[test]
    fn test_escape_ampersand() {
        assert_eq!(escape("a & b"), "a &amp; b");
    }

    #[test]
    fn test_escape_less_than() {
        assert_eq!(escape("a < b"), "a &lt; b");
    }

    #[test]
    fn test_escape_greater_than() {
        assert_eq!(escape("a > b"), "a &gt; b");
    }

    #[test]
    fn test_escape_double_quote() {
        assert_eq!(escape("a \"b\" c"), "a &quot;b&quot; c");
    }

    #[test]
    fn test_escape_single_quote() {
        assert_eq!(escape("a 'b' c"), "a &#39;b&#39; c");
    }

    #[test]
    fn test_escape_multiple() {
        assert_eq!(
            escape("<script>alert('xss')</script>"),
            "&lt;script&gt;alert(&#39;xss&#39;)&lt;/script&gt;"
        );
    }

    #[test]
    fn test_no_escape_needed() {
        assert_eq!(escape("Hello, world!"), "Hello, world!");
    }
}
