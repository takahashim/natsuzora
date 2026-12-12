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

- `eval.rs`: `render` (and `eval_nodes_exec`, `eval_node_exec`,
  `eval_each_exec` under it) computes exactly what the specification
  functions `eval_nodes`, `eval_node`, `eval_each` say, for every
  template and every input value: name resolution (innermost scope
  first, then the root; first key wins), truthiness, the modifier
  table, `each` with its shadowing check, and the error that comes
  first. The specification is a port of `formal/Natsuzora/Spec/Prim.lean`
  and `Eval.lean`, written as functions because evaluation is
  deterministic.
- `text.rs`: HTML escaping and decimal integers equal their
  specifications (`escape_seq`, `dec_int`).
- `xss.rs`: the Lean `xss_safe` theorem for that specification. If a
  template has no `unsecure` node, every `<`, `>`, `"`, `'` in the
  output is written in the template text. Together with the above,
  this is a statement about the code that runs.

## What is not (yet)

- The lexer, trim, and parser (`Loads`): this crate takes an AST.
- `include` and partials; the checked-template audit.
- The data check (spec 3.2): the caller must reject numbers that are
  not integers before building a `Value`.
- The agreement of the specification with the Lean one is by port and
  review, not by proof. The shared tests and the Lean worker
  (difftest) are what check the port.
- Trusted: Verus and `vstd` (including `String`/`Vec` specifications).
