# natsuzora-core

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
- `tag.rs`: reading the inside of a tag (variables, `unsecure`, `if` /
  `else` / `unless` / `each`, `include` with its arguments). Port of
  `parseTag` in `Parser.lean`.
- `block.rs`: matching blocks and building the tree. Port of `PState` and
  `parse` in `Parser.lean`.
- `eval.rs`: evaluation. Name resolution (innermost scope first, then the
  root; first key wins), truthiness, the modifier table, `each` with its
  shadowing check, the error that comes first. Port of `Spec/Prim.lean` and
  `Spec/Eval.lean`, as functions since evaluation is deterministic.
- `text.rs`: HTML escaping and decimal integers equal their specifications.
- `xss.rs`: the Lean `xss_safe` theorem for the evaluation specification. If
  a template has no `unsecure` node, every `<`, `>`, `"`, `'` in the output is
  written in the template text.

The specification of the tree uses `Seq<char>` mirrors of the AST
(`SNode`), since a spec cannot build a `String`; `view_node` relates an
executable node to its mirror.

## Tests

`tests/shared.rs` runs the repository's shared cases (`tests/*.json`)
against the verified renderer: 265 pass, none fail. Skipped: cases with
partials or `include`, hex-byte templates, and data with non-integer
numbers.

## What is not (yet)

- `include` and partials. A template with an `include` tag is rejected as a
  parse error, which the Lean reference does not do. The checked-template
  audit is also missing.
- The data check (spec 3.2): the caller must reject numbers that are not
  integers before building a `Value`. Invalid UTF-8 input (spec 2.0) is the
  caller's job too; `render_source` takes a `&str`.
- The agreement of the specification functions with the Lean relations is
  by port and review, and by the shared tests above, not by proof. The Lean
  worker (difftest) is the next check.
- Recursion depth: rendering recurses once per node of a block and per
  nested block, so a very long node list uses a long stack.
- Trusted: Verus and `vstd` (including the `String` / `Vec` specifications).
