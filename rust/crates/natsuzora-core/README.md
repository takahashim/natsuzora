# natsuzora-core

> This crate is an implementation detail of [`natsuzora`](../natsuzora/README.md),
> released together with it, with no API of its own that is kept stable. Use
> `natsuzora`.

The renderer of Natsuzora, written so that Verus checks it. Unlike the
mirror models in `rust/proofs/`, the proofs here are about the code
that runs: `cargo build` erases the proof annotations and compiles the
same functions Verus verified.

```text
cargo verus verify -p natsuzora-core     # needs cargo-verus (see .github/workflows/verus.yml)
cargo test -p natsuzora-core
```

## What is proved

`api::render_source(src, root)` runs the whole pipeline, and the result is
proved equal to the composition of the specification functions, for every
input. The layers, each proved equal to its specification:

- `lex.rs`: splitting the source into text and tags (`{[{]}` escape, the
  first `]}` ends a tag, trim marks). Port of `lex` in `Lexer.lean`.
- `trim.rs`: whitespace control and the removal of comments. Port of
  `applyTrim` in `Lexer.lean`.
- `args.rs`: the names of an `include`'s arguments are pairwise different (the
  one predicate and the one check that the tag parser and `include` share).
- `tag/`: reading the inside of a tag (variables, `unsecure`, `if` /
  `else` / `unless` / `each`, `include` with its arguments). Port of
  `parseTag` in `Parser.lean`. `ident.rs` holds characters, words and
  reserved words, `path.rs` paths and `include` arguments, `mod.rs` the tag.
- `block.rs`: matching blocks and building the tree. Port of `PState` and
  `parse` in `Parser.lean`.
- `eval/`: evaluation (`spec.rs` is the specification, `exec.rs` the renderer
  proved equal to it, `view.rs` how the renderer's state reads as the
  specification's environment).  Name resolution (innermost scope first, then the
  root; first key wins), truthiness, the modifier table, `each` with its
  shadowing check, the error that comes first, and `include`: the cycle
  check, the missing partial, a partial that does not parse, the arguments
  resolved in the caller's scope before any is bound, and the body rendered
  with the partial's name on the stack. Port of `Spec/Prim.lean` and
  `Spec/Eval.lean`, as functions since evaluation is deterministic.
- `proofs/` (`lexrel.rs`, `trimrel.rs`, `props.rs`, `prov.rs`, `literal.rs`): what the Lean
  development proves of its reference, proved here of the specification: the
  lexer's output is well formed and writes back to the source; trimming keeps
  the tags; the order of evaluation, the `include` scopes, where errors come
  from; the output is text and escaped data (and unescaped data only with
  `unsecure`); any text can be output as a literal.
- `audit.rs`: the audit behind checked templates. `audit_nodes` and
  `first_unsafe_partial` (which says which partial) are proved equal to
  `no_unsecure_nodes` and `partials_safe`, and `render_checked` renders only if both hold, and then
  every special character of the output is in the text of the template or of
  a partial (the `xss_safe` theorem, for the code that runs).
- `data.rs`: the data check (spec 3.2): the root is an object and every number
  is an integer in -(2^53-1)..=2^53-1. Port of `RootOk` / `ValueOk`. A number
  that is not an integer is a `Value::Float`.
- `partials.rs`: the partials as the specification reads them (views used by
  `api.rs` and the proofs).
- `api.rs`: the pipeline in the language's order: a template that does not
  read, then bad data (`Type`), then evaluation; `render_bytes` also decodes
  UTF-8. Partials are parsed once (`prepare_partials`, proved equal to the
  specification's reading of each source) and `render_prepared` renders a
  parsed template with them; `include` reads the parsed body.
- `text.rs`: HTML escaping and decimal integers equal their specifications.
- `proofs/xss.rs`: the Lean `xss_safe` theorem for the evaluation specification. If
  a template and the partials it can read have no `unsecure` node, every `<`,
  `>`, `"`, `'` in the output is written in the template text or in a
  partial's text.

The specification of the tree uses `Seq<char>` mirrors of the AST
(`SNode`), since a spec cannot build a `String`; `view_node` relates an
executable node to its mirror.

## Reading `serde_json` data

`json::from_serde` (feature `serde_json`, on by default) turns a
`serde_json::Value` into the core's `Value`. It is not verified and does not
parse or print JSON: it reads the data as `serde_json` gives it, and only
decides what a number is (`as_i64`; else an integral `f64` in range is the
integer it stands for; else `Float`). Everything else about the data is
checked by the verified `data::check_root`. Trusted: `serde_json`.

The core's `Value` borrows the strings of the `serde_json` value (`Value<'a>`
holds `&'a str`), so reading it allocates only the arrays and the objects.
Against the implementation before the core, on komadome-rs's pages
(`cargo bench -p natsuzora --bench engine`), a render takes 6 to 22% longer
(0.3 to 1 µs on a page of a few KB; 0.5 ms on 10,000 rows). The rest is
those allocations. Reading the `serde_json` value without copying it would
remove them; it needs the specification and the proofs to be stated over an
abstraction of the data, which has not been done.

## Tests

`tests/shared.rs` runs the repository's shared cases (`tests/*.json`)
against the verified renderer, partials included, through `json::from_serde`.
Skipped: hex-byte templates and partials (the difftest harness runs those).

## How this meets the Lean development

See [VERIFICATION.md](VERIFICATION.md): what is proved, what is a port checked
by reading and by tests, and what Lean proves that is not proved here.

## Differential tests

`natsuzora-difftest/tests/core_differential.rs` runs the core (`run_core` in
`runner.rs`, which also does the data check and the UTF-8 check) against the
Rust and Ruby implementations and the Lean worker:

- generated well-formed templates (the harness's usual generator);
- all shared tests, hex-byte cases and non-integer data included (373);
- "noise" templates: random sequences of valid and malformed tags with
  partials, so that acceptance and rejection, every kind of error, include
  cycles and shadowing are compared too.

Run with `NATSUZORA_DIFFTEST_LEAN_CMD=formal/.lake/build/bin/worker` to
include Lean; `PROPTEST_CASES=50000` for more. At 20,000 to 50,000 cases each,
the core agrees with all three.

## What is not (yet)

- Invalid UTF-8 (spec 2.0) is handled: `render_bytes` takes the template and
  the partials as bytes, decodes them with the standard library, and is proved
  to report a template that is not valid UTF-8 as a syntax error and to read
  a partial that is not as `{[`.
- The agreement of the specification functions with the Lean relations is
  by port and review, not by proof. It is checked by the shared tests and
  by the differential tests below.
- Performance: the names in scope are copied when bound, a render copies
  the structure of the data (see above), and parsing is
  about 8% slower than the current implementation (19 komadome-rs templates,
  184 KB: 0.66 ms against 0.62 ms, once per run; `parse_profile` in
  `natsuzora-difftest/examples` shows where the time goes).
- Stack: a list of nodes is walked, rendered, audited and dropped node by
  node, so a long run of nodes (200,000 in `natsuzora/tests/long_templates.rs`,
  on a 256 KB stack) does not use the stack. Nesting does: each level of
  `if`, `unless`, `each` or `include` takes stack frames, so a template
  nested tens of thousands deep (as in the implementation before the core)
  would overflow it.
- Trusted: Verus and `vstd` (including the `String` / `Vec` specifications),
  and the stable parts of the Rust standard library. Where the core uses one
  that has no specification in `vstd`, a small function states what it relies
  on and the body is the standard call: today that is `decode_exec`
  (`core::str::from_utf8`, accepting exactly RFC 3629's byte sequences) and
  `block::string_of_vec` (collecting characters into a `String`), and
  `html::split_before` and `html::split_first` (splitting a `str` at an
  ASCII byte, or after its first character). The
  decision is that stable standard-library behavior is part of the trusted
  base and is not re-proved.
