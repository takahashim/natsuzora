//! The verified core against the current implementation on komadome-rs's
//! templates and contexts (the fixtures of `natsuzora`'s engine benchmark).
//!
//! Prints the output check (the two must agree) and timings:
//! - old: `Template::render` on a template parsed once, partials cached
//!   (how komadome-rs uses it);
//! - core: the same, with the data read into the core's `Value` for every
//!   render (komadome-rs builds the data for each page and renders it once),
//!   with the data already read, and the template parsed once.

use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use natsuzora::{Partials, Template};
use natsuzora_core::api::{borrow_partials, prepare_partials, render_prepared, render_source};
use natsuzora_core::json::from_serde;
use natsuzora_core::parse::{chars_of, parse_chars};
use serde_json::{json, Value as Json};

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../natsuzora/benches/fixtures")
}

fn read(p: &Path) -> String {
    std::fs::read_to_string(p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

fn collect(dir: &Path, root: &Path, out: &mut Vec<(String, String)>) {
    for e in std::fs::read_dir(dir).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() {
            collect(&p, root, out);
        } else if p.extension().is_some_and(|x| x == "ntzr") {
            let rel = p.strip_prefix(root).unwrap().to_string_lossy().to_string();
            let file = p.file_name().unwrap().to_string_lossy().to_string();
            if let Some(stem) = file.strip_prefix('_') {
                let dir = Path::new(&rel).parent().unwrap().to_string_lossy().to_string();
                let name = format!("/{}", Path::new(&dir).join(stem.trim_end_matches(".ntzr")).display());
                out.push((name, read(&p)));
            }
        }
    }
}

fn median(mut f: impl FnMut(), runs: usize) -> Duration {
    for _ in 0..(runs / 5).max(3) {
        f();
    }
    let mut times: Vec<Duration> = (0..runs)
        .map(|_| {
            let t = Instant::now();
            f();
            t.elapsed()
        })
        .collect();
    times.sort();
    times[runs / 2]
}

fn scaled(mut ctx: Json, key: &str, times: usize) -> Json {
    let items = ctx[key].as_array().unwrap().clone();
    ctx[key] = Json::Array(items.iter().cycle().take(items.len() * times).cloned().collect());
    ctx
}

fn main() {
    let templates = fixtures().join("templates");
    let ctx = |n: &str| -> Json {
        serde_json::from_str(&read(&fixtures().join("contexts").join(format!("{n}.json")))).unwrap()
    };
    let mut partial_sources = Vec::new();
    collect(&templates, &templates, &mut partial_sources);
    let old_partials = Partials::new(&templates).unwrap();
    let policy = natsuzora_core::html::Policy::default();
    let owned = prepare_partials(&partial_sources, &policy);
    let prepared = borrow_partials(&policy, &owned);

    let rows: Vec<Json> = (1..=10_000)
        .map(|i| json!({"id": i, "title": format!("作品<{i}>&"), "author": {"name": format!("著者{i}")}}))
        .collect();
    let list_src = "<ul>{[#each works as w]}<li><a href=\"/w/{[ w.id ]}\">{[ w.title ]}</a>\
                    {[#if w.author]} ({[ w.author.name ]}){[/if]}</li>\n{[/each]}</ul>"
        .to_string();

    let pages: Vec<(&str, String, Json)> = vec![
        ("cards_show", read(&templates.join("cards/show.ntzr")), ctx("cards_show")),
        ("people_show", read(&templates.join("people/show.ntzr")), ctx("people_show")),
        (
            "people_show_300_works",
            read(&templates.join("people/show.ntzr")),
            scaled(ctx("people_show"), "works", 300),
        ),
        ("whatsnew_index", read(&templates.join("whatsnew/index.ntzr")), ctx("whatsnew_index")),
        ("top_index", read(&templates.join("top/index.ntzr")), ctx("top_index")),
        ("list_10000_rows", list_src, json!({ "works": rows })),
    ];

    println!(
        "{:<24} {:>8} | {:>10} | {:>10} {:>10} {:>10} | {:>7}",
        "page", "json KB", "old", "core+copy", "core", "core", "output"
    );
    println!(
        "{:<24} {:>8} | {:>10} | {:>10} {:>10} {:>10} |",
        "", "", "render", "parse+copy", "copy only", "render only"
    );
    for (label, source, data) in &pages {
        let old_tpl = Template::parse(source).unwrap().with_partials(&old_partials);
        let old_out = old_tpl.render(data).unwrap();
        let kb = serde_json::to_vec(data).unwrap().len() / 1024;

        // The core: parsed once; the partial is read from the list on each include.
        let nodes = parse_chars(&chars_of(source)).ok().expect("core parses the template");
        let anns = natsuzora_core::api::analyze_template(&policy, &nodes).ok().expect("context");
        let value = from_serde(data);
        let core_out = render_prepared(&nodes, &anns, &value, &prepared, &policy).ok().expect("core renders");
        let same = if core_out == old_out { "same" } else { "DIFFERENT" };
        let via_source = render_source(source, &value, &partial_sources, &policy).ok().unwrap();
        assert_eq!(via_source, core_out);

        let runs = if *label == "list_10000_rows" || label.contains("300") { 30 } else { 400 };
        let t_old = median(|| drop(old_tpl.render(data).unwrap()), runs);
        let t_copy = median(
            || {
                let v = from_serde(data);
                drop(v);
            },
            runs,
        );
        let t_all = median(
            || {
                let v = from_serde(data);
                drop(render_prepared(&nodes, &anns, &v, &prepared, &policy));
            },
            runs,
        );
        let t_render = median(
            || {
                drop(render_prepared(&nodes, &anns, &value, &prepared, &policy));
            },
            runs,
        );
        println!(
            "{label:<24} {kb:>8} | {:>10.1?} | {:>10.1?} {:>10.1?} {:>10.1?} | {same:>7}",
            t_old, t_all, t_copy, t_render
        );
    }

    // Parsing the templates (komadome-rs does this once per run).
    let mut files = Vec::new();
    fn walk(d: &Path, out: &mut Vec<PathBuf>) {
        for e in std::fs::read_dir(d).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() {
                walk(&p, out);
            } else if p.extension().is_some_and(|x| x == "ntzr") {
                out.push(p);
            }
        }
    }
    walk(&templates, &mut files);
    let sources: Vec<String> = files.iter().map(|p| read(p)).collect();
    let bytes: usize = sources.iter().map(String::len).sum();
    let t_old = median(|| for s in &sources { drop(Template::parse(s).unwrap()); }, 50);
    let t_core = median(|| for s in &sources { drop(parse_chars(&chars_of(s))); }, 50);
    println!(
        "\nparse {} templates ({} KB): old {:.1?}, core {:.1?}",
        sources.len(),
        bytes / 1024,
        t_old,
        t_core
    );
}
