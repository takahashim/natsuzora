//! Checked templates: no `unsecure` output anywhere, in the template or in the
//! partials it can reach.

use natsuzora::{render_checked, NatsuzoraError, ParseErrorKind, Partials, Template};
use serde_json::json;
use std::fs;

fn parse_error(result: natsuzora::Result<natsuzora::CheckedTemplate>) -> natsuzora::ParseError {
    match result {
        Err(NatsuzoraError::ParseError(e)) => e,
        Err(e) => panic!("expected a parse error, got {e:?}"),
        Ok(_) => panic!("expected a parse error, got a template"),
    }
}

#[test]
fn a_template_without_unsecure_renders_like_any_other() {
    let source = "<p>{[ name ]}</p>{[#if on]}{[#each xs as x]}{[ x ]},{[/each]}{[/if]}";
    let data = json!({"name": "<b>&'\"", "on": true, "xs": ["<", ">"]});
    let checked = Template::parse_checked(source).unwrap().render(&data).unwrap();
    let plain = Template::parse(source).unwrap().render(&data).unwrap();
    assert_eq!(checked, plain);
    assert_eq!(checked, "<p>&lt;b&gt;&amp;&#39;&quot;</p>&lt;,&gt;,");
}

#[test]
fn unsecure_is_refused_wherever_it_is() {
    for (source, line, column) in [
        ("{[!unsecure x ]}", 1, 3),
        ("a\n{[!unsecure x ]}", 2, 3),
        ("{[#if a]}{[!unsecure x ]}{[/if]}", 1, 12),
        // In the branch that is not taken as well.
        ("{[#if a]}t{[#else]}{[!unsecure x ]}{[/if]}", 1, 22),
        ("{[#unless a]}{[!unsecure x ]}{[/unless]}", 1, 16),
        ("{[#each xs as x]}{[!unsecure x ]}{[/each]}", 1, 20),
        ("{[#if a]}{[#each xs as x]}{[#unless b]}{[!unsecure x ]}{[/unless]}{[/each]}{[/if]}", 1, 42),
    ] {
        let e = parse_error(Template::parse_checked(source));
        assert_eq!(e.kind, ParseErrorKind::Syntax, "{source}");
        assert!(e.message.contains("unsecure"), "{source}: {}", e.message);
        assert_eq!((e.location.line, e.location.column), (line, column), "{source}");
        // The plain parse accepts it.
        assert!(Template::parse(source).is_ok());
    }
}

#[test]
fn the_free_function_refuses_too() {
    assert_eq!(render_checked("{[ x ]}", &json!({"x": "<"})).unwrap(), "&lt;");
    assert!(render_checked("{[!unsecure x ]}", &json!({"x": "<"})).is_err());
}

fn partials_dir(files: &[(&str, &str)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    for (name, text) in files {
        fs::write(dir.path().join(name), text).unwrap();
    }
    dir
}

#[test]
fn partials_without_unsecure_are_included() {
    let dir = partials_dir(&[("_card.ntzr", "<i>{[ t ]}</i>{[!include /inner ]}"), ("_inner.ntzr", "[{[ t ]}]")]);
    let partials = Partials::new(dir.path()).unwrap();
    let page = Template::parse_checked("{[!include /card t=x ]}")
        .unwrap()
        .with_partials(&partials);
    assert_eq!(page.render(&json!({"x": "<"})).unwrap(), "<i>&lt;</i>[&lt;]");
}

#[test]
fn a_partial_with_unsecure_is_refused_before_anything_is_rendered() {
    let dir = partials_dir(&[
        ("_card.ntzr", "ok{[!include /inner ]}"),
        // Two includes down.
        ("_inner.ntzr", "x\n{[#if t]}{[!unsecure t ]}{[/if]}"),
        ("_plain.ntzr", "fine"),
    ]);
    let partials = Partials::new(dir.path()).unwrap();
    let page = Template::parse_checked("{[!include /plain ]}{[#if no]}{[!include /card ]}{[/if]}")
        .unwrap()
        .with_partials(&partials);
    // The include is in a branch that is not taken: the partial is refused all the same.
    let e = page.render(&json!({"no": false, "t": "<"})).unwrap_err();
    let NatsuzoraError::WithIncludeTrace { trace, source } = e else {
        panic!("expected a trace, got {e:?}");
    };
    assert!(trace.starts_with("/inner ("), "{trace}");
    let NatsuzoraError::ParseError(p) = *source else {
        panic!("expected a parse error");
    };
    assert!(p.message.contains("unsecure"));
    assert_eq!((p.location.line, p.location.column), (2, 12));
}

#[test]
fn the_data_check_and_other_errors_still_come_through() {
    let dir = partials_dir(&[]);
    let partials = Partials::new(dir.path()).unwrap();
    let page = Template::parse_checked("{[ x ]}{[!include /missing ]}")
        .unwrap()
        .with_partials(&partials);
    assert!(matches!(
        page.render(&json!({"x": 1})),
        Err(NatsuzoraError::IncludeError { .. })
    ));
    assert!(matches!(
        Template::parse_checked("{[ x ]}").unwrap().render(&json!({"x": 1.5})),
        Err(NatsuzoraError::TypeError { .. })
    ));
}
