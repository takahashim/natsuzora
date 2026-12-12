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
  shadowing check, the error that comes first, and `include`: the cycle
  check, the missing partial, a partial that does not parse, the arguments
  resolved in the caller's scope before any is bound, and the body rendered
  with the partial's name on the stack. Port of `Spec/Prim.lean` and
  `Spec/Eval.lean`, as functions since evaluation is deterministic.
- `text.rs`: HTML escaping and decimal integers equal their specifications.
- `xss.rs`: the Lean `xss_safe` theorem for the evaluation specification. If
  a template and the partials it can read have no `unsecure` node, every `<`,
  `>`, `"`, `'` in the output is written in the template text or in a
  partial's text.

The specification of the tree uses `Seq<char>` mirrors of the AST
(`SNode`), since a spec cannot build a `String`; `view_node` relates an
executable node to its mirror.

## Tests

`tests/shared.rs` runs the repository's shared cases (`tests/*.json`)
against the verified renderer, partials included: 330 pass, none fail.
Skipped: hex-byte templates and partials, and data with non-integer numbers.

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

- The data check (spec 3.2): the caller must reject numbers that are not
  integers before building a `Value`. Invalid UTF-8 (spec 2.0) is the
  caller's job too; the API takes `&str`, and partials as `&str`. (The
  difftest harness does both.)
- The checked-template audit.
- The agreement of the specification functions with the Lean relations is
  by port and review, not by proof. It is checked by the shared tests and
  by the differential tests below.
- One branch of the `include` specification is a guard that cannot be
  reached: when the stack is as long as the list of partials (the stack
  holds distinct names of listed partials, so a further `include` finds
  every name on it). It exists to make the recursion's measure
  (partials not yet on the stack) well founded, and returns the include
  error. The reachability is argued, not proved.
- Performance: a partial is parsed each time it is included, and the names
  in scope are copied when bound. Recursion depth is one frame per node of
  a node list, so a very long list uses a long stack.
- Trusted: Verus and `vstd` (including the `String` / `Vec` specifications).
