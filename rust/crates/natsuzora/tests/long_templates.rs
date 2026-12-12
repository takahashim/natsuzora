//! A template with a very long run of nodes must not use the stack for each of
//! them: parsing, rendering, the audit of a checked template, building the AST
//! and dropping all work on a thread with a small stack, in a debug build too.

use natsuzora::{Template, ParseErrorKind};
use serde_json::json;

const NODES: usize = 200_000;

fn on_a_small_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn a_long_run_of_tags() {
    on_a_small_stack(|| {
        let source = "{[ a ]}".repeat(NODES);
        let template = Template::parse(&source).unwrap();
        let out = template.render(&json!({"a": "<"})).unwrap();
        assert_eq!(out.len(), NODES * "&lt;".len());
        assert_eq!(template.ast().nodes().len(), NODES);
    });
}

#[test]
fn a_long_run_of_text_and_tags_in_a_checked_template() {
    on_a_small_stack(|| {
        let source = "t{[ a ]}".repeat(NODES);
        let checked = Template::parse_checked(&source).unwrap();
        let out = checked.render(&json!({"a": "&"})).unwrap();
        assert_eq!(out.len(), NODES * "t&amp;".len());
        // And one `unsecure` at the very end is found.
        let source = format!("{source}{{[!unsecure a ]}}");
        assert!(Template::parse_checked(&source).is_err());
    });
}

#[test]
fn a_long_run_inside_a_block() {
    on_a_small_stack(|| {
        let source = format!("{{[#each xs as x]}}{}{{[/each]}}", "{[ x ]}".repeat(NODES));
        let out = Template::parse(&source)
            .unwrap()
            .render(&json!({"xs": ["a", "b"]}))
            .unwrap();
        assert_eq!(out.len(), 2 * NODES);
    });
}

#[test]
fn a_long_template_that_does_not_parse_is_an_error() {
    on_a_small_stack(|| {
        let source = format!("{}{{[#if a]}}", "{[ a ]}".repeat(NODES));
        let e = match Template::parse(&source) {
            Err(natsuzora::NatsuzoraError::ParseError(e)) => e,
            _ => panic!("expected a parse error"),
        };
        assert_eq!(e.kind, ParseErrorKind::Syntax);
        assert!(e.message.contains("never closed"), "{}", e.message);
    });
}
