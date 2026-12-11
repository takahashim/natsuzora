//! Benchmarks of parsing and rendering (`docs/engine-design.md`, "ベンチマーク").
//!
//! The templates are komadome-rs's (`fixtures/templates/`), and the contexts are those its unit
//! tests check against the templates' contracts (`fixtures/contexts/`). Rendering takes the data
//! by value, so each iteration gets a fresh copy made outside the timing.

use criterion::{criterion_group, criterion_main, BatchSize, Criterion, Throughput};
use natsuzora::Natsuzora;
use serde_json::{json, Value};
use std::hint::black_box;
use std::path::{Path, PathBuf};

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("benches/fixtures")
}

fn templates_dir() -> PathBuf {
    fixtures().join("templates")
}

fn read(path: &Path) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

fn context(name: &str) -> Value {
    serde_json::from_str(&read(
        &fixtures().join("contexts").join(format!("{name}.json")),
    ))
    .unwrap()
}

fn template_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            template_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "ntzr") {
            out.push(path);
        }
    }
}

fn parse(c: &mut Criterion) {
    let mut files = Vec::new();
    template_files(&templates_dir(), &mut files);
    files.sort();
    let sources: Vec<String> = files.iter().map(|p| read(p)).collect();
    let bytes: usize = sources.iter().map(String::len).sum();

    let mut group = c.benchmark_group("parse");
    group.throughput(Throughput::Bytes(bytes as u64));
    group.bench_function(format!("komadome_{}_templates", sources.len()), |b| {
        b.iter(|| {
            for s in &sources {
                black_box(Natsuzora::parse(black_box(s)).unwrap());
            }
        })
    });
    group.finish();
}

/// A context with its list multiplied `times`, for a page with many rows.
fn scaled(mut ctx: Value, key: &str, times: usize) -> Value {
    let items = ctx[key].as_array().unwrap().clone();
    ctx[key] = Value::Array(
        items
            .iter()
            .cycle()
            .take(items.len() * times)
            .cloned()
            .collect(),
    );
    ctx
}

fn render(c: &mut Criterion) {
    let pages = [
        ("cards_show", "cards/show", context("cards_show")),
        ("people_show", "people/show", context("people_show")),
        (
            "people_show_300_works",
            "people/show",
            scaled(context("people_show"), "works", 300),
        ),
        (
            "whatsnew_index",
            "whatsnew/index",
            context("whatsnew_index"),
        ),
        // top/index includes top/body: the partial is read and parsed in each render.
        ("top_index", "top/index", context("top_index")),
    ];

    let mut group = c.benchmark_group("render");
    for (label, name, data) in pages {
        let source = read(&templates_dir().join(format!("{name}.ntzr")));
        let tpl = Natsuzora::parse_with_includes(&source, templates_dir()).unwrap();
        let out = tpl
            .render(data.clone())
            .unwrap_or_else(|e| panic!("{label}: {e}"));
        group.throughput(Throughput::Bytes(out.len() as u64));
        group.bench_function(label, |b| {
            b.iter_batched(
                || data.clone(),
                |d| tpl.render(d).unwrap(),
                BatchSize::SmallInput,
            )
        });
    }

    // A long list: 10,000 rows of three variables and an `if`.
    let source = "<ul>{[#each works as w]}<li><a href=\"/w/{[ w.id ]}\">{[ w.title ]}</a>\
                  {[#if w.author]} ({[ w.author.name ]}){[/if]}</li>\n{[/each]}</ul>";
    let rows: Vec<Value> = (1..=10_000)
        .map(|i| json!({"id": i, "title": format!("作品<{i}>&"), "author": {"name": format!("著者{i}")}}))
        .collect();
    let data = json!({ "works": rows });
    let tpl = Natsuzora::parse(source).unwrap();
    let out = tpl.render(data.clone()).unwrap();
    group.throughput(Throughput::Bytes(out.len() as u64));
    group.bench_function("list_10000_rows", |b| {
        b.iter_batched(
            || data.clone(),
            |d| tpl.render(d).unwrap(),
            BatchSize::LargeInput,
        )
    });
    group.finish();
}

criterion_group!(benches, parse, render);
criterion_main!(benches);
