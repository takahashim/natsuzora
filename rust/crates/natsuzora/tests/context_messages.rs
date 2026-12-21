//! The reason in a context error names the attribute or the place, and
//! prints no more of the data than the scheme or one rejected character.

use natsuzora::NatsuzoraError;
use serde_json::json;

fn message(template: &str, data: serde_json::Value) -> String {
    match natsuzora::render(template, &data) {
        Err(NatsuzoraError::ContextError { message, .. }) => message,
        other => panic!("expected a context error for {template:?}, got {other:?}"),
    }
}

#[test]
fn a_script_attribute_is_named() {
    let m = message("<a onclick=\"{[ x ]}\">", json!({"x": "f()"}));
    assert!(m.contains("\"onclick\" attribute of <a>") && m.contains("data- attribute"), "{m}");
}

#[test]
fn places_outside_a_value_are_named() {
    assert!(message("<a title=v{[ x ]}>", json!({"x": "t"})).contains("unquoted attribute value"));
    assert!(message("<script>{[ x ]}</script>", json!({"x": "t"})).contains("inside <script>"));
    assert!(message("<!-- {[ x ]} -->", json!({"x": "t"})).contains("HTML comment"));
    assert!(message("<{[ x ]}>", json!({"x": "t"})).contains("right after `<`"));
    assert!(message("<a title=\"{[ x ]}\"{[!unsecure x ]}>", json!({"x": "t"})).contains("only allowed in text"));
}

#[test]
fn blocks_say_what_must_match() {
    let m = message("<a {[#if c]}title=\"{[#else]}href=\"{[/if]}x\">", json!({"c": true}));
    assert!(m.contains("branches"), "{m}");
    let m = message("{[#each xs as v]}<a {[/each]}", json!({"xs": []}));
    assert!(m.contains("`each`"), "{m}");
}

#[test]
fn a_refused_url_names_the_scheme_only() {
    let m = message("<a href=\"{[ x ]}\">", json!({"x": "javascript:alert(document.cookie)"}));
    assert!(m.contains("\"javascript\""), "{m}");
    assert!(!m.contains("cookie") && !m.contains("alert"), "{m}");
}

#[test]
fn a_refused_style_value_names_one_character() {
    let m = message("<div style=\"color: {[ c ]}\">", json!({"c": "red; secret"}));
    assert!(m.contains("\";\"") || m.contains("';'"), "{m}");
    assert!(!m.contains("secret"), "{m}");
}
