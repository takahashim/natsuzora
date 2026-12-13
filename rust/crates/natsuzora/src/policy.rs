//! The policy of output contexts (spec 4.7.7): which attributes are
//! forbidden, which are read as URLs or as CSS values, and which URL schemes
//! are allowed.

/// An item of a [`Policy`] that holds names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PolicyItem {
    /// Attributes where an interpolation is not allowed (`srcdoc`, ...).
    ForbiddenAttrs,
    /// Prefixes of such attributes (`on`, for event handlers).
    ForbiddenPrefixes,
    /// Attributes whose value is a CSS value (`style`).
    CssAttrs,
    /// Attributes whose value is a URL (`href`, `src`, ...).
    UrlAttrs,
    /// Parts of a name that make an attribute a URL (`src`, `uri`, `url`).
    UrlParts,
    /// The URL schemes allowed (`http`, `https`, `mailto`, `tel`).
    Schemes,
}

/// The policy of output contexts (spec 4.7.7). Names are compared with
/// ASCII letters lowercased; they are stored lowercased.
///
/// The default is strict. A policy can be tightened (forbid an attribute
/// that a client-side framework evaluates, say) or loosened (allow
/// interpolation in `style` without the CSS value check, allow the `data`
/// scheme). Loosening gives up the safety of spec 4.7 for what was loosened.
/// Two things are never allowed, whatever the policy: the schemes
/// `javascript` and `vbscript`, and interpolation in the contents of
/// `script` and `style` elements.
///
/// ```rust
/// use natsuzora::{Policy, PolicyItem, Template};
/// use serde_json::json;
///
/// let policy = Policy::default()
///     .add(PolicyItem::ForbiddenPrefixes, &["x-on:"])
///     .remove(PolicyItem::CssAttrs, &["style"]);
/// let page = Template::parse_with_policy("<p style=\"{[ s ]}\">", &policy).unwrap();
/// assert_eq!(page.render(&json!({"s": "color: red"})).unwrap(), "<p style=\"color: red\">");
/// assert!(Template::parse_with_policy("<p x-on:click=\"{[ s ]}\">", &policy).is_err());
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Policy {
    forbidden_attrs: Vec<String>,
    forbidden_prefixes: Vec<String>,
    forbidden_element_attrs: Vec<(String, String)>,
    css_attrs: Vec<String>,
    url_attrs: Vec<String>,
    url_parts: Vec<String>,
    schemes: Vec<String>,
}

fn lower(name: &str) -> String {
    name.chars().map(|c| c.to_ascii_lowercase()).collect()
}

fn owned(names: &[&str]) -> Vec<String> {
    names.iter().map(|n| n.to_string()).collect()
}

/// `editNames`: remove, then add the names that are not there yet.
fn edit<T: PartialEq + Clone>(list: &mut Vec<T>, add: &[T], remove: &[T]) {
    list.retain(|x| !remove.contains(x));
    for a in add {
        if !list.contains(a) {
            list.push(a.clone());
        }
    }
}

impl Default for Policy {
    /// The default policy (spec 4.7.7).
    fn default() -> Self {
        Self {
            forbidden_attrs: owned(&["srcdoc", "to", "from", "values", "by"]),
            forbidden_prefixes: owned(&["on"]),
            forbidden_element_attrs: [("script", "src"), ("script", "href"), ("base", "href")]
                .iter()
                .map(|(e, a)| (e.to_string(), a.to_string()))
                .collect(),
            css_attrs: owned(&["style"]),
            url_attrs: owned(&[
                "action", "background", "cite", "classid", "codebase", "data", "dynsrc", "formaction",
                "href", "icon", "longdesc", "lowsrc", "manifest", "poster", "src",
            ]),
            url_parts: owned(&["src", "uri", "url"]),
            schemes: owned(&["http", "https", "mailto", "tel"]),
        }
    }
}

impl Policy {
    fn list(&mut self, item: PolicyItem) -> &mut Vec<String> {
        match item {
            PolicyItem::ForbiddenAttrs => &mut self.forbidden_attrs,
            PolicyItem::ForbiddenPrefixes => &mut self.forbidden_prefixes,
            PolicyItem::CssAttrs => &mut self.css_attrs,
            PolicyItem::UrlAttrs => &mut self.url_attrs,
            PolicyItem::UrlParts => &mut self.url_parts,
            PolicyItem::Schemes => &mut self.schemes,
        }
    }

    /// This policy with `names` added to `item`.
    pub fn add(mut self, item: PolicyItem, names: &[&str]) -> Self {
        let names: Vec<String> = names.iter().map(|n| lower(n)).collect();
        edit(self.list(item), &names, &[]);
        self
    }

    /// This policy with `names` removed from `item`.
    pub fn remove(mut self, item: PolicyItem, names: &[&str]) -> Self {
        let names: Vec<String> = names.iter().map(|n| lower(n)).collect();
        edit(self.list(item), &[], &names);
        self
    }

    /// This policy with the attribute `attribute` of the element `element`
    /// forbidden.
    pub fn forbid_element_attr(mut self, element: &str, attribute: &str) -> Self {
        edit(&mut self.forbidden_element_attrs, &[(lower(element), lower(attribute))], &[]);
        self
    }

    /// This policy without the attribute `attribute` of the element
    /// `element` among the forbidden ones.
    pub fn allow_element_attr(mut self, element: &str, attribute: &str) -> Self {
        edit(&mut self.forbidden_element_attrs, &[], &[(lower(element), lower(attribute))]);
        self
    }

    /// The names of `item`.
    pub fn names(&self, item: PolicyItem) -> &[String] {
        match item {
            PolicyItem::ForbiddenAttrs => &self.forbidden_attrs,
            PolicyItem::ForbiddenPrefixes => &self.forbidden_prefixes,
            PolicyItem::CssAttrs => &self.css_attrs,
            PolicyItem::UrlAttrs => &self.url_attrs,
            PolicyItem::UrlParts => &self.url_parts,
            PolicyItem::Schemes => &self.schemes,
        }
    }

    /// The forbidden attributes of elements, as (element, attribute).
    pub fn forbidden_element_attrs(&self) -> &[(String, String)] {
        &self.forbidden_element_attrs
    }

    /// The policy as the verified core takes it.
    /// The policy as the verified core takes it.
    #[doc(hidden)]
    pub fn to_core(&self) -> natsuzora_core::html::Policy {
        self.core()
    }

    pub(crate) fn core(&self) -> natsuzora_core::html::Policy {
        fn chars(names: &[String]) -> Vec<Vec<char>> {
            names.iter().map(|n| n.chars().collect()).collect()
        }
        natsuzora_core::html::Policy {
            forbidden_attrs: chars(&self.forbidden_attrs),
            forbidden_prefixes: chars(&self.forbidden_prefixes),
            forbidden_elem_attrs: self
                .forbidden_element_attrs
                .iter()
                .map(|(e, a)| (e.chars().collect(), a.chars().collect()))
                .collect(),
            css_attrs: chars(&self.css_attrs),
            url_attrs: chars(&self.url_attrs),
            url_parts: chars(&self.url_parts),
            schemes: chars(&self.schemes),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn edits_lowercase_and_keep_order() {
        let p = Policy::default()
            .add(PolicyItem::Schemes, &["DATA", "http"])
            .remove(PolicyItem::Schemes, &["TEL"]);
        assert_eq!(p.names(PolicyItem::Schemes), ["http", "https", "mailto", "data"]);
        let p = p.allow_element_attr("SCRIPT", "src").forbid_element_attr("iframe", "SRC");
        assert_eq!(
            p.forbidden_element_attrs(),
            [
                ("script".to_string(), "href".to_string()),
                ("base".to_string(), "href".to_string()),
                ("iframe".to_string(), "src".to_string())
            ]
        );
    }
}
