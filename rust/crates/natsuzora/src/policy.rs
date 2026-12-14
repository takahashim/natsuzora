//! The attributes the user forbids interpolation in, in addition to the fixed
//! rules of spec 4.7.7.

/// The attributes where an interpolation is not allowed, in addition to the
/// fixed rules of spec 4.7.7 (event handlers, `srcdoc`, `script src`, ...):
/// a list of names and a list of prefixes. Names are compared with ASCII
/// letters lowercased, with the attribute's name and with its compared name
/// (without `data-`, or after the first `:`); they are stored lowercased.
///
/// Forbidding an attribute does not change how its value is read (a URL
/// attribute still has its template text read as a URL), and a policy can
/// only forbid more: the default forbids nothing in addition.
///
/// ```rust
/// use natsuzora::{Policy, Template};
/// use serde_json::json;
///
/// let policy = Policy::default().forbid_prefix("x-on:").forbid_attr("hx-get");
/// assert!(Template::parse_with_policy("<a x-on:click=\"{[ s ]}\">", &policy).is_err());
/// let page = Template::parse_with_policy("<p title=\"{[ s ]}\">", &policy).unwrap();
/// assert_eq!(page.render(&json!({"s": "t"})).unwrap(), "<p title=\"t\">");
/// ```
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Policy {
    forbidden_attrs: Vec<String>,
    forbidden_prefixes: Vec<String>,
}

fn lower(name: &str) -> String {
    name.chars().map(|c| c.to_ascii_lowercase()).collect()
}

fn push_new(list: &mut Vec<String>, name: &str) {
    let name = lower(name);
    if !list.contains(&name) {
        list.push(name);
    }
}

impl Policy {
    /// This policy with the attribute named `name` forbidden.
    pub fn forbid_attr(mut self, name: &str) -> Self {
        push_new(&mut self.forbidden_attrs, name);
        self
    }

    /// This policy with the attributes whose names start with `prefix` forbidden.
    pub fn forbid_prefix(mut self, prefix: &str) -> Self {
        push_new(&mut self.forbidden_prefixes, prefix);
        self
    }

    /// The names forbidden in addition.
    pub fn forbidden_attrs(&self) -> &[String] {
        &self.forbidden_attrs
    }

    /// The prefixes forbidden in addition.
    pub fn forbidden_prefixes(&self) -> &[String] {
        &self.forbidden_prefixes
    }

    /// The rules as the verified core takes them.
    #[doc(hidden)]
    pub fn to_core(&self) -> natsuzora_core::html::Policy {
        self.core()
    }

    pub(crate) fn core(&self) -> natsuzora_core::html::Policy {
        fn chars(names: &[String]) -> Vec<Vec<char>> {
            names.iter().map(|n| n.chars().collect()).collect()
        }
        natsuzora_core::html::Policy {
            extra_attrs: chars(&self.forbidden_attrs),
            extra_prefixes: chars(&self.forbidden_prefixes),
            ..natsuzora_core::html::Policy::default()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_are_lowercased_and_kept_once() {
        let p = Policy::default().forbid_attr("HX-ON").forbid_attr("hx-on").forbid_prefix("X-On:");
        assert_eq!(p.forbidden_attrs(), ["hx-on"]);
        assert_eq!(p.forbidden_prefixes(), ["x-on:"]);
    }
}
