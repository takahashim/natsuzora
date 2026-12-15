//! The reason of a context error (spec 4.7), for the error message.
//!
//! The verified core only says that the analysis or a value check failed
//! (`Error::Context`). Why is worked out here from the state the analysis
//! was in at the node, and, for a value check, from the value. This code is
//! not part of the proof: a wrong message is a wrong message and cannot let
//! a value through. It never prints more of the data than the scheme (at
//! most 16 characters) or one rejected character.

use natsuzora_core::html::{AttrKind, EPos, EUrl, Html, Policy};
use natsuzora_core::types::Node;

fn s(v: &[char]) -> String {
    v.iter().collect()
}

/// Why an interpolation, `unsecure` or `include` cannot stand in the state
/// `st`, or why the text, the branches or the body of a block fail from it.
pub(crate) fn static_reason(policy: &Policy, st: &Html, node: &Node) -> String {
    match node {
        Node::Var(..) => var_reason(policy, st),
        Node::Unsecure(_) => format!("`unsecure` is only allowed in text, not {}", place(st)),
        Node::Include(..) => format!("`include` is only allowed in text, not {}", place(st)),
        Node::If(..) | Node::Unless(..) => {
            "the branches of this block end in different places in the HTML (for example one inside an attribute value and one outside it); \
             close every tag and attribute value that a branch opens"
                .to_string()
        }
        Node::Each(..) => {
            "the body of this `each` must end in the same place in the HTML where it starts, so that it can repeat; \
             close every tag and attribute value that the body opens"
                .to_string()
        }
        Node::Text(_) => match st {
            Html::Tag(_, _, EPos::Quoted(n, _, _, EUrl::AfterData)) => format!(
                "after an interpolation at the start of the \"{}\" attribute, the template text must not contain `:` or `&`: \
                 the scheme of the URL could not be checked",
                s(n)
            ),
            Html::Tag(_, _, EPos::Quoted(n, _, _, EUrl::Head(_))) => format!(
                "the template text at the start of the \"{}\" attribute must not contain `&`: it could write a scheme as a character reference",
                s(n)
            ),
            _ => "the template text is not allowed here".to_string(),
        },
    }
}

fn var_reason(policy: &Policy, st: &Html) -> String {
    match st {
        Html::Tag(e, _, EPos::Quoted(n, _, kind, _)) => {
            if *kind == AttrKind::Forbidden {
                let what = format!("an interpolation is not allowed in the \"{}\" attribute of <{}>", s(n), s(e));
                if s(n).starts_with("data-") {
                    format!("{what} (its name makes it a script attribute; if it holds only data, allow it with the policy)")
                } else {
                    format!(
                        "{what} (its value runs as script or names a script; \
                         put the data in a data- attribute and read it from the script)"
                    )
                }
            } else {
                let _ = policy;
                format!("an interpolation is not allowed in the \"{}\" attribute of <{}> (forbidden by the policy)", s(n), s(e))
            }
        }
        _ => format!("an interpolation is not allowed {}", place(st)),
    }
}

/// Where the state is, in words that follow "is not allowed".
fn place(st: &Html) -> String {
    match st {
        Html::Data => "in text".to_string(),
        Html::TagOpen => "right after `<` (it cannot make a tag name)".to_string(),
        Html::EndTagOpen => "right after `</` (it cannot make a tag name)".to_string(),
        Html::Markup(_) => "in a `<!` declaration".to_string(),
        Html::Bogus => "in a bogus comment".to_string(),
        Html::Comment(_) => "inside an HTML comment (a value could end it)".to_string(),
        Html::Plaintext => "inside <plaintext>".to_string(),
        Html::Raw(name, k) => {
            if *k > 0 {
                format!("in the middle of the end tag </{}>", s(name))
            } else {
                format!("inside <{}> (its content is script or style; put the data in a data- attribute instead)", s(name))
            }
        }
        Html::Tag(e, _, pos) => match pos {
            EPos::Name => format!("inside the name of <{}>", s(e)),
            EPos::Between | EPos::AttrName(_) | EPos::AfterAttrName(_) | EPos::BeforeValue(_) => {
                format!("inside the tag <{}> but outside a quoted attribute value (write name=\"{{[ x ]}}\")", s(e))
            }
            EPos::Unquoted => format!("in an unquoted attribute value of <{}> (quote the value)", s(e)),
            EPos::Quoted(n, ..) => format!("in the \"{}\" attribute of <{}>", s(n), s(e)),
        },
    }
}

/// Why the value of an interpolation, a string that is escaped afterwards,
/// does not pass the check of its place (spec 4.7.4, 4.7.5).
pub(crate) fn value_reason(st: &Html, value: &str) -> String {
    match st {
        Html::Tag(e, _, EPos::Quoted(n, _, AttrKind::Css, _)) => {
            let bad = value.chars().find(|c| !css_char(*c));
            match bad {
                Some(c) => format!(
                    "the value is not allowed in the \"{}\" attribute of <{}>: it contains {:?} \
                     (allowed: ASCII letters and digits, space and # % . , - _)",
                    s(n),
                    s(e),
                    c
                ),
                None => format!("the value is not allowed in the \"{}\" attribute of <{}>", s(n), s(e)),
            }
        }
        Html::Tag(e, _, EPos::Quoted(n, _, AttrKind::Url, url)) => {
            let prefix: &[char] = match url {
                EUrl::Head(p) => p,
                _ => &[],
            };
            let what = match scheme_of(prefix, value, matches!(url, EUrl::Head(p) if p.is_empty())) {
                Some(sch) if matches!(url, EUrl::Head(_)) => format!("it has the scheme \"{sch}\" (allowed: http, https, mailto, tel, or a relative URL)"),
                _ => "it has a scheme, and an interpolation comes before it in the value, so the scheme cannot be checked".to_string(),
            };
            format!("the value is not allowed at the start of the \"{}\" attribute of <{}>: {what}", s(n), s(e))
        }
        _ => "the value is not allowed here".to_string(),
    }
}

fn css_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, ' ' | '#' | '%' | '.' | ',' | '-' | '_')
}

/// The scheme the browser would read from the template text `prefix` and the
/// value, if it is a short plain word (so that no data is printed).
fn scheme_of(prefix: &[char], value: &str, strip_leading: bool) -> Option<String> {
    let mut t: Vec<char> = prefix.iter().copied().chain(value.chars()).filter(|c| !matches!(c, '\t' | '\n' | '\r')).collect();
    if strip_leading {
        let n = t.iter().take_while(|c| **c <= ' ').count();
        t.drain(..n);
    }
    let end = t.iter().position(|c| matches!(c, ':' | '/' | '\\' | '?' | '#'))?;
    if t[end] != ':' || end == 0 || end > 16 {
        return None;
    }
    let word: String = t[..end].iter().map(|c| c.to_ascii_lowercase()).collect();
    word.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '+' | '-' | '.')).then_some(word)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_scheme_is_read_like_the_browser() {
        assert_eq!(scheme_of(&[], " JavaScript:x", true).as_deref(), Some("javascript"));
        assert_eq!(scheme_of(&[], "ja\tva:x", true).as_deref(), Some("java"));
        assert_eq!(scheme_of(&[], "a/b:c", true), None);
        assert_eq!(scheme_of(&['j', 'a'], "vascript:x", false).as_deref(), Some("javascript"));
        assert_eq!(scheme_of(&[], "a-very-long-scheme-name:x", true), None);
    }
}
