//! Integration tests for include directive using shared fixture files.
//!
//! Mirrors Ruby's include_spec.rb, using the same fixture templates
//! from tests/fixtures/templates/.

use natsuzora::{NatsuzoraError, Partials, Template};
use serde_json::json;
use std::fs;
use std::path::PathBuf;

fn fixtures_dir() -> PathBuf {
    let manifest_dir = env!("CARGO_MANIFEST_DIR");
    PathBuf::from(manifest_dir)
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("tests")
        .join("fixtures")
}

fn templates_dir() -> PathBuf {
    fixtures_dir().join("templates")
}

fn include_root() -> PathBuf {
    templates_dir().join("shared")
}

fn render_template(name: &str, data: serde_json::Value) -> Result<String, NatsuzoraError> {
    let path = templates_dir().join(format!("{name}.ntzr"));
    let source =
        fs::read_to_string(&path).unwrap_or_else(|_| panic!("Failed to read {}", path.display()));
    render_source(&source, data)
}

fn render_source(source: &str, data: serde_json::Value) -> Result<String, NatsuzoraError> {
    let partials = Partials::new(include_root())?;
    Template::parse(source)?
        .with_partials(&partials)
        .render(&data)
}

// ============================================================================
// Basic include
// ============================================================================

#[test]
fn include_simple_partial() {
    let result = render_template("simple", json!({})).unwrap();
    assert_eq!(result.trim(), "Hello from simple partial");
}

#[test]
fn include_partial_with_argument() {
    let result = render_template("greeting", json!({"user": {"name": "Alice"}})).unwrap();
    assert_eq!(result.trim(), "Hello, Alice!");
}

#[test]
fn include_partial_directly() {
    let result =
        render_source("{[!include /greeting name=name ]}", json!({"name": "Bob"})).unwrap();
    assert_eq!(result.trim(), "Hello, Bob!");
}

// ============================================================================
// Nested path includes
// ============================================================================

#[test]
fn include_from_nested_directory() {
    let result = render_source(
        "{[!include /components/card title=t body=b ]}",
        json!({"t": "Title", "b": "Body text"}),
    )
    .unwrap();
    assert!(result.contains("<div class=\"card\">"));
    assert!(result.contains("<h2>Title</h2>"));
    assert!(result.contains("<p>Body text</p>"));
}

#[test]
fn include_button_component() {
    let result = render_source(
        "{[!include /components/button className=cls label=lbl ]}",
        json!({"cls": "btn-primary", "lbl": "Click me"}),
    )
    .unwrap();
    assert_eq!(
        result.trim(),
        "<button class=\"btn-primary\">Click me</button>"
    );
}

// ============================================================================
// Include with each loop
// ============================================================================

#[test]
fn include_renders_multiple_cards() {
    let result = render_template(
        "card_list",
        json!({
            "cards": [
                {"title": "Card 1", "body": "Body 1"},
                {"title": "Card 2", "body": "Body 2"}
            ]
        }),
    )
    .unwrap();
    assert!(result.contains("<h2>Card 1</h2>"));
    assert!(result.contains("<h2>Card 2</h2>"));
    assert!(result.contains("<p>Body 1</p>"));
    assert!(result.contains("<p>Body 2</p>"));
    assert_eq!(result.matches("<div class=\"card\">").count(), 2);
}

// ============================================================================
// Two-level nested includes (/nav/menu includes /nav/item)
// ============================================================================

#[test]
fn include_two_level_navigation_menu() {
    let result = render_template(
        "nav_only",
        json!({
            "navItems": [
                {"label": "Home", "url": "/", "active": true},
                {"label": "About", "url": "/about", "active": false},
                {"label": "Contact", "url": "/contact", "active": false}
            ]
        }),
    )
    .unwrap();
    assert!(result.contains("<nav>"));
    assert!(result.contains("<ul>"));
    assert!(result.contains("<strong>Home</strong>"));
    assert!(result.contains("<a href=\"/about\">About</a>"));
    assert!(result.contains("<a href=\"/contact\">Contact</a>"));
    assert_eq!(result.matches("<li>").count(), 3);
}

// ============================================================================
// Three-level nested includes (layout → header → nav → item)
// ============================================================================

#[test]
fn include_three_level_full_page() {
    let result = render_template(
        "full_page",
        json!({
            "site": {
                "title": "My Site",
                "year": 2024,
                "nav": [
                    {"label": "Home", "url": "/", "active": true},
                    {"label": "Blog", "url": "/blog", "active": false}
                ]
            },
            "page": {
                "title": "Welcome",
                "cards": [
                    {"title": "Feature 1", "body": "Description 1"},
                    {"title": "Feature 2", "body": "Description 2"}
                ]
            }
        }),
    )
    .unwrap();

    // HTML structure
    assert!(result.contains("<!DOCTYPE html>"));
    assert!(result.contains("<title>Welcome - My Site</title>"));

    // Header with nested nav
    assert!(result.contains("<header>"));
    assert!(result.contains("<h1>My Site</h1>"));
    assert!(result.contains("<nav>"));
    assert!(result.contains("<strong>Home</strong>"));
    assert!(result.contains("<a href=\"/blog\">Blog</a>"));

    // Main content with cards
    assert!(result.contains("<main>"));
    assert!(result.contains("<h2>Welcome</h2>"));
    assert!(result.contains("<div class=\"cards\">"));
    assert!(result.contains("<h2>Feature 1</h2>"));
    assert!(result.contains("<h2>Feature 2</h2>"));

    // Footer
    assert!(result.contains("<footer>"));
    assert!(result.contains("&copy; 2024 My Site"));
}

#[test]
fn include_full_page_empty_cards() {
    let result = render_template(
        "full_page",
        json!({
            "site": {
                "title": "My Site",
                "year": 2024,
                "nav": []
            },
            "page": {
                "title": "Empty Page",
                "cards": []
            }
        }),
    )
    .unwrap();

    assert!(result.contains("<title>Empty Page - My Site</title>"));
    assert!(!result.contains("<div class=\"cards\">"));
}

// ============================================================================
// Include argument shadowing
// ============================================================================

#[test]
fn include_allows_shadowing_in_scope() {
    let result = render_source(
        "{[ name ]} -> {[!include /greeting name=other ]} -> {[ name ]}",
        json!({"name": "Original", "other": "Shadowed"}),
    )
    .unwrap();
    assert_eq!(result.trim(), "Original -> Hello, Shadowed!\n -> Original");
}

// ============================================================================
// Include with path arguments
// ============================================================================

#[test]
fn include_with_nested_path_argument() {
    let result = render_source(
        "{[!include /greeting name=user.profile.displayName ]}",
        json!({"user": {"profile": {"displayName": "Charlie"}}}),
    )
    .unwrap();
    assert_eq!(result.trim(), "Hello, Charlie!");
}

// ============================================================================
// Include inside conditional
// ============================================================================

#[test]
fn include_inside_if_true() {
    let result = render_source(
        "{[#if showGreeting]}{[!include /greeting name=name ]}{[/if]}",
        json!({"showGreeting": true, "name": "Dave"}),
    )
    .unwrap();
    assert_eq!(result.trim(), "Hello, Dave!");
}

#[test]
fn include_inside_if_false() {
    let result = render_source(
        "{[#if showGreeting]}{[!include /greeting name=name ]}{[/if]}",
        json!({"showGreeting": false, "name": "Dave"}),
    )
    .unwrap();
    assert_eq!(result, "");
}

// ============================================================================
// Error cases
// ============================================================================

#[test]
fn include_missing_partial_error() {
    let result = render_source("{[!include /nonexistent ]}", json!({}));
    assert!(matches!(result, Err(NatsuzoraError::IncludeError { .. })));
    if let Err(NatsuzoraError::IncludeError { message }) = result {
        assert!(
            message.contains("not found"),
            "Expected 'not found' in: {message}"
        );
    }
}

#[test]
fn include_double_dot_path_error() {
    // '..' causes parse error because '.' is not valid in include names
    let result = render_source("{[!include /path/../traversal ]}", json!({}));
    assert!(result.is_err());
}

#[test]
fn include_double_slash_error() {
    // '//' causes parse error because second '/' is not followed by valid identifier
    let result = render_source("{[!include /path//double ]}", json!({}));
    assert!(result.is_err());
}

#[test]
fn partials_are_kept_across_renders_and_templates() {
    let dir = tempfile::tempdir().unwrap();
    let partial = dir.path().join("_greeting.ntzr");
    fs::write(&partial, "Hello, {[ name ]}!").unwrap();

    let partials = Partials::new(dir.path()).unwrap();
    let first = Template::parse("{[!include /greeting ]}")
        .unwrap()
        .with_partials(&partials);
    let data = json!({"name": "Alice"});
    assert_eq!(first.render(&data).unwrap(), "Hello, Alice!");

    // Kept: a later edit on disk is not seen, by this template or by
    // another sharing the same partials.
    fs::write(&partial, "Bye").unwrap();
    let second = Template::parse("[{[!include /greeting ]}]")
        .unwrap()
        .with_partials(&partials);
    assert_eq!(first.render(&data).unwrap(), "Hello, Alice!");
    assert_eq!(second.render(&data).unwrap(), "[Hello, Alice!]");

    // New partials read the file again.
    let fresh = Template::parse("{[!include /greeting ]}")
        .unwrap()
        .with_partials(&Partials::new(dir.path()).unwrap());
    assert_eq!(fresh.render(&data).unwrap(), "Bye");
}

#[test]
fn a_partial_that_fails_to_load_is_not_kept() {
    let dir = tempfile::tempdir().unwrap();
    let partials = Partials::new(dir.path()).unwrap();
    let template = Template::parse("{[!include /late ]}")
        .unwrap()
        .with_partials(&partials);

    assert!(template.render(&json!({})).is_err());
    fs::write(dir.path().join("_late.ntzr"), "here").unwrap();
    assert_eq!(template.render(&json!({})).unwrap(), "here");
}

#[test]
fn templates_render_in_parallel() {
    let partials = Partials::new(include_root()).unwrap();
    let template = Template::parse("{[!include /greeting name=name ]}")
        .unwrap()
        .with_partials(&partials);
    std::thread::scope(|s| {
        let handles: Vec<_> = (0..8)
            .map(|i| {
                let template = &template;
                s.spawn(move || template.render(&json!({ "name": format!("n{i}") })))
            })
            .collect();
        for (i, handle) in handles.into_iter().enumerate() {
            let out = handle.join().unwrap().unwrap();
            assert!(out.contains(&format!("n{i}")), "{out}");
        }
    });
}

#[test]
fn an_error_is_still_reported_when_a_partial_is_edited_between_reads() {
    let dir = tempfile::tempdir().unwrap();
    let partial = dir.path().join("_a.ntzr");
    fs::write(&partial, "ok").unwrap();
    let partials = Partials::new(dir.path()).unwrap();
    let template = Template::parse("{[!include /a ]}{[ missing ]}")
        .unwrap()
        .with_partials(&partials);
    assert_eq!(template.render(&json!({"missing": "!"})).unwrap(), "ok!");
    // The partial is kept by the handle, so the edit is not seen by the
    // render; the error is the template's own.
    fs::write(&partial, "{[ bad").unwrap();
    assert!(matches!(
        template.render(&json!({})),
        Err(NatsuzoraError::UndefinedVariable { .. })
    ));
}

/// The location of an error in a partial is in the text the core parsed, even
/// if the file is edited afterwards.
#[test]
fn error_location_in_a_partial_follows_the_text_the_core_read() {
    use natsuzora::{NatsuzoraError, Partials, Template};
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("_p.ntzr");
    std::fs::write(&file, "x {[ missing ]}").unwrap();
    let partials = Partials::new(dir.path()).unwrap();
    let page = Template::parse("{[!include /p ]}").unwrap().with_partials(&partials);
    let location = |page: &Template| match page.render(&serde_json::json!({})) {
        Err(NatsuzoraError::WithIncludeTrace { source, .. }) => match *source {
            NatsuzoraError::UndefinedVariable { location, .. } => (location.line, location.column),
            other => panic!("unexpected {other:?}"),
        },
        other => panic!("unexpected {other:?}"),
    };
    assert_eq!(location(&page), (1, 6));
    // The partial is kept after it is read; an edit is not seen (spec 4.6),
    // and neither is it in the location of the error.
    std::fs::write(&file, "\n\nx {[ missing ]}").unwrap();
    assert_eq!(location(&page), (1, 6));
}

/// A partial that does not parse is reported with the includes that led to it.
#[test]
fn a_syntax_error_in_a_nested_partial_names_the_whole_route() {
    use natsuzora::{Partials, Template};
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("_a.ntzr"), "{[!include /bad ]}").unwrap();
    std::fs::write(dir.path().join("_bad.ntzr"), "{[ $ ]}").unwrap();
    let partials = Partials::new(dir.path()).unwrap();
    let page = Template::parse("{[!include /a ]}").unwrap().with_partials(&partials);
    let message = page.render(&serde_json::json!({})).unwrap_err().to_string();
    let route = message.split("within include ").nth(1).unwrap_or_default();
    assert!(route.contains("/a (") && route.contains("> /bad ("), "{message}");
}
