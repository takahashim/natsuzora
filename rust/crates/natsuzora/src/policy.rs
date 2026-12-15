//! The attributes the user forbids interpolation in, and the `data-`
//! attributes the user names as not being script attributes, in addition to
//! the fixed rules of spec 4.7.7.

/// The attributes where an interpolation is not allowed, in addition to the
/// fixed rules of spec 4.7.7 (event handlers, `srcdoc`, `script src`, ...):
/// a list of names and a list of prefixes. Names are compared with ASCII
/// letters lowercased, with the attribute's name and with its compared name
/// (without `data-`, or after the first `:`); they are stored lowercased.
///
/// Forbidding an attribute does not change how its value is read (a URL
/// attribute still has its template text read as a URL), and forbidding can
/// only forbid more: the default forbids nothing in addition. Naming a
/// `data-` attribute with [`Policy::allow_data_attr`] is the one way to
/// loosen a rule; a forbidden attribute stays forbidden.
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
    allowed_data: Vec<String>,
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

    /// This policy with the `data-` attribute named `name` not read as a script
    /// attribute (spec 4.7.7): `data-to`, `data-from`, `data-by`, `data-values`
    /// and `data-on...` are read as script attributes unless they are named here.
    /// A name that does not start with `data-` has no effect.
    pub fn allow_data_attr(mut self, name: &str) -> Self {
        push_new(&mut self.allowed_data, name);
        self
    }

    /// The `data-` attributes not read as script attributes.
    pub fn allowed_data(&self) -> &[String] {
        &self.allowed_data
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
            allow_data: chars(&self.allowed_data),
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
        let p = Policy::default().allow_data_attr("Data-To").allow_data_attr("data-to");
        assert_eq!(p.allowed_data(), ["data-to"]);
    }

    #[test]
    fn a_data_attribute_can_be_named_but_not_a_script_attribute() {
        use serde_json::json;
        let data = json!({"x": "t"});
        let policy = Policy::default().allow_data_attr("data-to").allow_data_attr("onclick");
        assert_eq!(
            crate::Template::parse_with_policy("<a data-to=\"{[ x ]}\">", &policy).unwrap().render(&data).unwrap(),
            "<a data-to=\"t\">"
        );
        assert!(crate::Template::parse("<a data-to=\"{[ x ]}\">").is_err());
        assert!(crate::Template::parse_with_policy("<a onclick=\"{[ x ]}\">", &policy).is_err());
    }
}
