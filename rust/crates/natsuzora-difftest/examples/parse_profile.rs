//! Where the parse time of the verified core goes, layer by layer, on
//! komadome-rs's templates.
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use natsuzora_core::block::parse_items_exec;
use natsuzora_core::lex::lex_exec;
use natsuzora_core::parse::{chars_of, parse_chars};
use natsuzora_core::trim::trim_exec;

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

fn median(mut f: impl FnMut(), runs: usize) -> Duration {
    for _ in 0..10 {
        f();
    }
    let mut t: Vec<Duration> = (0..runs)
        .map(|_| {
            let s = Instant::now();
            f();
            s.elapsed()
        })
        .collect();
    t.sort();
    t[runs / 2]
}

fn main() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../natsuzora/benches/fixtures/templates");
    let mut files = Vec::new();
    walk(&dir, &mut files);
    let sources: Vec<String> = files.iter().map(|p| std::fs::read_to_string(p).unwrap()).collect();
    let chars: Vec<Vec<char>> = sources.iter().map(|s| chars_of(s)).collect();
    let toks: Vec<_> = chars.iter().map(|c| lex_exec(c).ok().unwrap()).collect();
    let items: Vec<_> = toks.iter().map(|t| trim_exec(t)).collect();

    let n = 100;
    let old = median(|| for s in &sources { drop(natsuzora::Template::parse(s).unwrap()); }, n);
    let all = median(|| for s in &sources { drop(parse_chars(&chars_of(s))); }, n);
    let a = median(|| for s in &sources { drop(chars_of(s)); }, n);
    let b = median(|| for c in &chars { drop(lex_exec(c)); }, n);
    let c = median(|| for t in &toks { drop(trim_exec(t)); }, n);
    let d = median(|| for i in &items { drop(parse_items_exec(i)); }, n);
    println!("old parse         {old:>10.1?}");
    println!("core, all         {all:>10.1?}");
    println!("  chars_of        {a:>10.1?}");
    println!("  lex             {b:>10.1?}");
    println!("  trim            {c:>10.1?}");
    println!("  tags + blocks   {d:>10.1?}");
}
