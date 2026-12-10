# Changelog

Monorepo-wide changelog (spec, Rust, Ruby, tree-sitter).
Gem-specific details: [ruby/CHANGELOG.md](ruby/CHANGELOG.md).

## Unreleased

### Added
- Formal specification in Lean 4 (`formal/`, `spec/formal.md`): the Lean
  worker answers the difftest protocol and is the oracle for the
  differential driver (`NATSUZORA_DIFFTEST_LEAN_CMD`).
- Lean proofs of the truthiness and stringification tables, the HTML
  escape, what a trim removes, the include cycle error, where a tag ends,
  the order of checks, per-iteration shadowing, that a trim removes exactly
  what the spec says, that a variable is escaped, that the include fuel
  is sufficient, and that the parser accepts exactly the
  grammar (`formal/Natsuzora/Grammar.lean`): every tag form and the block
  structure, with an unambiguous grammar, and that the lexer succeeds
  exactly on the inputs the lexical grammar (`LexGrammar.lean`) describes;
  `applyTrim` keeps the tags and only removes whitespace from texts; inputs
  that do not match the grammar are rejected before the data check
  (`formal/Natsuzora/Proofs.lean`).
- Differential driver: JSONL case files and the shared tests can be
  checked against external workers; the generated cases are also
  compared with the Lean worker (`lean_agrees`).

### Changed
- Spec: out-of-range integers and data that is not an object are type
  errors, checked over the whole input data (3.2); the order of checks
  (6); which text a trim applies to (4.3.3); the order in which an
  `include` is evaluated (4.6.2.1); include name segments cannot be
  reserved words (4.5.5).

### Fixed
- Rust, Ruby: a tag that never closes at the end of the input (`{[`,
  `{[-`) was silently accepted; it is now a syntax error (spec 6).
- Rust, Ruby: an include name segment that is a reserved word other than
  `if`, `unless`, `else`, `each`, `as` (`/true`, `/include`, ...) was
  accepted; it is now a reserved word error (spec 4.5.5).

## 0.4.1

### Added
- Differential testing harness between the Rust and Ruby implementations
  (`spec/difftest.md`): `natsuzora-difftest` crate (proptest generator)
  and `ruby/exe/natsuzora-difftest-worker` (JSONL worker).

### Changed
- Comment content is raw-scanned to the first `]}`; any characters are
  now allowed inside `{[% ... ]}` (all implementations).
- Ruby: `LexerError` is now a subclass of `ParseError`.

### Fixed
- Rust: syntax errors inside partials stay `ParseError` (were
  reclassified as `IncludeError`).
- tree-sitter: comment content ending with `]` now parses.

## 0.4.0

- Spec v4.0: variable modifiers `?` / `!`.
- Subaru contract language integrated (`Natsuzora::Contract`,
  `natsuzora-contract` crate, `tests/contract/`).
- Resource limits against pathological input.
- Ruby: render input wrapped in `Natsuzora::Payload` (breaking for
  direct `Template#render` callers).
- Rust: `natsuzora-ast` merged into `natsuzora`; MSRV 1.74.

## 0.2.0

- Initial release: Rust and Ruby implementations, shared spec and test
  suite, tree-sitter grammar.
