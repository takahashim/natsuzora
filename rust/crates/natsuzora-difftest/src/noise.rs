//! Templates made of random pieces of the syntax, most of them malformed or
//! failing while rendering, for comparing what implementations accept and
//! reject.

use proptest::prelude::*;

/// Templates made of random pieces of the syntax, most of them tags with
/// a random inside, so most are malformed or fail while rendering: what the
/// core accepts and rejects must match the others.
pub fn noise_case() -> impl Strategy<Value = crate::TestCase> {
    const PIECES: &[&str] = &[
        " ", " ", "\n", "#if", "#else", "/if", "#unless", "/unless", "#each", "/each", " as ", "in",
        "x", "y", "z", "e", "n", "item", "x", ".", "?", "!", "!unsecure", "!include", "/p", "/q",
        "=", "a=x", "%", "-", "t", "if", "each", "null", "z.x", "y.n", "x.q",
    ];
    const TAGS: &[&str] = &[
        "{[ x ]}", "{[ x? ]}", "{[ e! ]}", "{[ e ]}", "{[ z.x ]}", "{[ n ]}", "{[ y ]}", "{[ nope ]}",
        "{[ x.q ]}", "{[ n.q ]}", "{[ item ]}", "{[ item? ]}", "{[#if x ]}", "{[#if e ]}", "{[#if y ]}",
        "{[#else]}", "{[/if]}", "{[#unless e ]}", "{[#unless x ]}", "{[/unless]}",
        "{[#each y as item ]}", "{[#each y as x ]}", "{[#each z as item ]}", "{[#each y as it ]}",
        "{[/each]}", "{[!unsecure x ]}", "{[!unsecure n ]}", "{[!include /p ]}", "{[!include /q ]}",
        "{[!include /q y=x ]}", "{[!include /p x=z.x ]}", "{[!include /nope ]}", "{[!include /p x=nope ]}", "{[!include /loop ]}",
        "{[%c]}", "{[- x -]}", "{[- n]}", "{[ x -]}", " ", "\n", "t", "{[{]}",
    ];
    let item = prop_oneof![
        6 => proptest::sample::select(TAGS).prop_map(|s| s.to_string()),
        1 => (
            proptest::collection::vec(proptest::sample::select(PIECES), 0..6),
            proptest::sample::select(&["", "-"][..]),
            proptest::sample::select(&["", "-"][..]),
        )
            .prop_map(|(inner, l, r)| format!("{{[{l}{}{r}]}}", inner.concat())),
        1 => proptest::sample::select(
            &["{[", "]}", "{[{]}", " \n  ", "\r\n", "t", "<", "&", "'", "\""][..]
        )
            .prop_map(|s| s.to_string()),
    ];
    (proptest::collection::vec(item, 0..7), proptest::bool::ANY).prop_map(|(items, with_partials)| {
        let data = serde_json::json!({
            "x": "a<b", "y": [1, "q", null], "z": {"x": "b", "n": 0}, "e": "", "n": 5
        });
        let mut partials = std::collections::BTreeMap::new();
        if with_partials {
            partials.insert("/p".to_string(), "P{[ x ]}{[!include /q ]}".to_string());
            partials.insert("/q".to_string(), "Q{[ y ]}{[ x? ]}".to_string());
            partials.insert("/loop".to_string(), "{[!include /loop ]}".to_string());
        }
        crate::TestCase {
            template: items.concat(),
            template_hex: None,
            data,
            partials,
            partials_hex: Default::default(),
            forbid: None,
            allow: None,
        }
    })
}

