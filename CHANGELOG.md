# Changelog

Monorepo-wide changelog (spec, Rust, Ruby, tree-sitter).
Gem-specific details: [ruby/CHANGELOG.md](ruby/CHANGELOG.md).

## 0.7.0

**Breaking: an interpolation is checked against where it is output, read as
HTML (spec 4.7, v4.3).** Before evaluation, the template text is read with a
small HTML state machine (after Go's `html/template`, made stricter), and the
place of each `{[ x ]}` is decided from the template alone. These are a new
error, `ContextError` (Rust: `NatsuzoraError::ContextError`, Ruby:
`Natsuzora::ContextError`), whatever the data and even in a branch not taken:
an interpolation inside a tag but not in a quoted attribute value, in an
attribute that runs script (`on...`, also after `data-`), `srcdoc`, an SVG
animation value, `script src`, `base href`, the contents of `script` and
`style`, in the middle of a raw-text end tag (`</te{[ x ]}xtarea>`),
or an HTML comment; `unsecure` and `include` anywhere but in text; a
partial that does not end in text; branches of `if`/`unless` and the body of
`each` that end in different places. At evaluation, a value at the head of a
URL attribute (`href`, `src`, names with `url`, `uri`, `src`, ...) must be a
relative URL or use `http`, `https`, `mailto` or `tel`, and a value in `style`
may hold only ASCII letters and digits, space, `#`, `%`, `.`, `,`, `-` and `_`
(a property's value, as in `color: {[ c ]};`, not a declaration). Tags inside
`noscript` are checked like any other: its contents are raw text only to a
browser with scripting on, and are HTML where a page is parsed by `DOMParser`.
The rules are fixed; data for a script goes in a `data-` attribute, read by
the script.
Rendering costs about the same as before; the analysis is part of the parse,
which takes about twice as long (`rust/docs/engine-design.md`).

**Forbidding more attributes, and naming `data-` attributes (spec 4.7.7).** The
rules above cannot be loosened, except in one place. A policy can forbid
interpolation in more attributes, by name or by prefix (Rust:
`natsuzora::Policy::default().forbid_prefix("x-on:")` with
`Template::parse_with_policy`; Ruby: `Natsuzora::Policy.new(forbidden_prefixes:
['x-on:'])` with the `policy:` keyword), for attributes a client-side framework
evaluates. It does not change how a value is read. And it can name `data-`
attributes that are not script attributes: `data-to`, `data-from`, `data-by`,
`data-values` and `data-on...` are read as script attributes, because the name
is compared without `data-`, unless the policy names them (Rust:
`Policy::default().allow_data_attr("data-to")`; Ruby: `allowed_data:
['data-to']`). Only `data-` names have an effect, so `onclick`, `srcdoc` and
`script src` cannot be named, and a forbidden attribute stays forbidden. A
named attribute is classified by the remaining rules, so one whose name is
also a URL attribute's (`data-onurl`, `data-src` on `script`) keeps the URL
checks.

**A context error says why.** The message names the attribute or the place
(inside `<script>`, a comment, an unquoted value, the branches of a block that
end in different places, ...), and for a refused value only the scheme (at
most 16 characters) or the one rejected character of a `style` value; the
data itself is not printed.

**Breaking: the minimum supported Rust version is 1.85 (it was 1.77)**, because
`natsuzora` now builds on `natsuzora-core`, whose `vstd` needs it.
**Breaking: `NatsuzoraError` is `#[non_exhaustive]`**, and has a new variant,
`UnsecureNotAllowed` (see below), so that adding one later is not a break. A
`match` on it needs a `_` arm.
`natsuzora-core` is a crate of its own, released with `natsuzora` and meant
only for it: `natsuzora` asks for exactly its own version of it
(`=0.7.0`), since the core's API changes between releases. (0.7.0-rc.1 did
not, and no longer builds without a lockfile now that there is a later core.)

### Added
- Rust: checked templates. `Template::parse_checked` / `parse_bytes_checked`
  give a `CheckedTemplate`, and `render_checked` parses and renders in one
  call. A template with `{[!unsecure ... ]}` output anywhere, in any branch,
  is refused (`NatsuzoraError::UnsecureNotAllowed`, with that tag's place: not a
  parse error, since the template is well formed), and rendering a `CheckedTemplate`
  refuses it if a partial it can reach has any (an error with the include
  trace), before anything is evaluated. Then every `<`, `>`, `"` and `'` in
  the output was written in the template or in a partial: no character of
  the data reaches the output unescaped. The audit and that guarantee are
  proved for the code that runs (`natsuzora-core`, `audit::render_checked`).
  `CheckedTemplate` is a type of its own, not a `Template`. The plain
  `Template` API is unchanged.

### Changed
- Rust: parsing and rendering are done by `natsuzora-core`, a renderer whose
  lexer, whitespace control, tag parser, block matching, evaluation (with
  `include`), data check and HTML escaping are proved, with Verus, equal to
  the Lean specification (`formal/`) for every input, and which is checked
  against the Lean worker, the Ruby implementation and the shared tests
  (`rust/crates/natsuzora-core/README.md`). What is accepted, the output and
  the class of every error are the core's. The public API is unchanged.
- Rust: the old lexer and parser are removed. `ast::parse` and
  `Template::ast` (the AST with locations, used by `natsuzora-contract`) are
  built from what the core parsed, with the same nodes and the same locations
  (checked against the old parser on the shared tests and on generated and
  random templates). The details of a runtime error (line and column, the
  name of an undefined variable, the include trace) are made from where the
  core says it failed (the node, the names visible there, the `include`s
  being evaluated); the crate has no second renderer.
- Rust: the messages of syntax errors are reworded, and say where and what is
  wrong without the old parser's internal token names: for example
  `Expected 'as', got ']}'` for `Expected KwAs, got Close`, and
  `'{[#if]}' block is never closed` (at the block's opening, not at the end of
  the input) for `Unexpected token: Eof`. The kind of error (`ParseError`,
  `ParseErrorKind::Syntax` or `ReservedWord`) is unchanged. When a template
  has several errors, the one reported may be another than before: the first
  tag that does not read, in order, rather than the first lexical error.
- Rust: the minimum Rust version is 1.85 (it was 1.77), for `vstd`, which
  `natsuzora-core` builds on.
- Rust: rendering reads the data into the core's value first (borrowing its
  strings), so a render takes a little longer: on komadome-rs's pages up to
  about 10% (at most half a microsecond on a page of a few KB), and 16% on a
  list of 10,000 rows (2.0 ms to 2.4 ms). Parsing takes about 10% longer.
  (Medians of three interleaved runs against 0.6.0, `cargo bench -p natsuzora
  --bench engine`; the noise is about 10%, and one page came out faster.)

## 0.6.0

### Changed
- Rust: `NatsuzoraError::ParseError` wraps the parser's `ParseError`
  (`ParseError(ast::ParseError)`) instead of holding a message and a
  location. `ParseError` has a `kind` (`ParseErrorKind::Syntax` or
  `ReservedWord`), a `message` and a `location`; a reserved word is told
  apart by its kind, not by its message. Code that matched
  `NatsuzoraError::ParseError { message, location }` must match
  `NatsuzoraError::ParseError(e)` and read `e.message` and `e.location`.
- Rust: lexical errors say what is wrong (`Unexpected character: '$'`,
  `Unclosed tag`, `Unclosed comment`) instead of a generic syntax error.
- Rust: rendering appends to one buffer and borrows the data: `each` no
  longer copies its array, and a partial is parsed once per render and
  shared rather than copied at each include. Long lists render about twice
  as fast (`rust/docs/engine-design.md`).
- Rust: `render` and the `render*` functions borrow the data
  (`&serde_json::Value`) instead of taking it by value, and read it as it
  is instead of converting it to an internal value type first. Callers
  pass `&data` and no longer clone data they keep. Forbidden values
  (spec 3.2) are still rejected before evaluation, in one pass over the
  data.
- Rust: the public API is `Template` and `Partials`.
  - `Natsuzora` is renamed `Template`. Create one with `Template::parse`
    or `Template::parse_bytes`, and render it with `render(&data)`.
  - Includes come from a `Partials` (an include root and a cache of
    parsed partials), passed with `Template::with_partials(&partials)`.
    Clones share the cache, so templates can share their partials. A
    partial is read and parsed when it is first included, kept after that,
    and not read again if its file changes. `Partials::new` fails at once
    if the root does not exist; before, every render failed. `Template`
    is `Send + Sync`.
  - `parse_with_includes`, `parse_bytes_with_includes`, `render_bytes`,
    `render_with_includes` and `render_bytes_with_includes` are removed;
    `natsuzora::render(source, &data)` remains. The AST root is
    `ast::Template` and is no longer re-exported at the crate root; nor
    are `IncludeLoader`, `LoaderError` and `Modifier` (use `ast::`).
  - Pages that include partials render several times faster.
- Rust: the lexer applies whitespace control and skips comments itself;
  the separate TokenProcessor pass and the `-` and `%` token types are
  gone. What a trim removes is in `ast/trim.rs`, written after
  `Spec/Trim.lean`.
- Ruby: error columns count characters, not bytes (spec 6.1), as in Rust.
  Parsing is faster: the line and column are found only for an error.
- Ruby: needs `lexer_kit` 0.9 and Ruby 3.3 or later.
- Rust: the minimum Rust version is 1.77 for `natsuzora` (thiserror 2.0.21
  needs it) and 1.85 for `natsuzora-contract` (clap, its default `cli`
  feature). Both declared 1.74 and did not build with it once their
  dependencies were updated. CI checks both, with the newest dependencies.

### Fixed
- Rust, Ruby: a `-` inside a tag other than right after `{[` or right
  before `]}` (`{[ a- ]}`, `{[-- a ]}`, `{[ - a ]}`) was dropped, and the
  tag accepted; it is a syntax error, as the grammar and the formal spec
  say. Shared tests in `tests/whitespace_control.json`.
- Rust: the location of a parse error from `Natsuzora::parse` and from a
  partial was line 0, column 0; it is now where the error is (spec 6.1).
  Invalid UTF-8 is reported at its first invalid byte.

## 0.5.0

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
  a reference semantics for evaluation (`Semantics.lean`) that agrees with the
  implementation for every input (`render_iff`), with determinism, composition,
  evaluation order, scoping, the phase in which each error can occur and escape
  safety (`xss_safe`) derived from it;
  the output is a concatenation of template text, escaped data and (only
  with `unsecure`) raw data (`output_provenance`);
  all 313 shared test cases are theorems about `render`
  (`formal/Natsuzora/Shared/`, generated by `formal/gen_golden.rb`);
  trim is specified independently of the implementation as two passes
  (`TrimSpec.lean`) and `applyTrim` is proved equal to it;
  the reference semantics is also stated without any implementation
  function (`Independent.lean`, `PrimSpec.lean`): name resolution, path
  walking, shadowing check, include arguments, partial lookup, truthiness,
  stringification, escaping, data validity and the `-` split of a tag body
  are relations, each proved equivalent to the function (`render_iff_I`);
  `applyTrim` keeps the tags and only removes whitespace from texts; inputs
  that do not match the grammar are rejected before the data check
  (`formal/Natsuzora/Proofs.lean`).
- Differential driver: JSONL case files and the shared tests can be
  checked against external workers; the generated cases are also
  compared with the Lean worker (`lean_agrees`).

### Changed
- **Stricter input (can reject templates that were accepted before):** invalid
  UTF-8 in a template or partial is a parse error (Ruby: a string in the input
  data is a type error); an include name segment that is a reserved word is
  an error; a tag that never closes at the end of the input is a syntax error.
- Spec v4.2 (`spec/spec.md`, `spec/bnf.md`): adds 2.0 (invalid UTF-8 is a
  parse error), clarifies 4.3.3 (trim of emptied texts), states that
  duplicate include argument names are a syntax error, and unifies
  `BANG`/`EXCLAIM` in `bnf.md`.
- Spec 2.0: templates and partials must be valid UTF-8 (RFC 3629); anything
  else is a parse error, checked once before lexing (for a partial, when its
  `include` is evaluated). Rust (`render_bytes`, `parse_bytes`; partial files
  read as bytes) and Ruby (`Lexer`) implement it; `tests/invalid_utf8.json`
  (bytes as hex: `template_hex`, `partials_hex`) is shared by Rust, Ruby and
  the Lean worker, and proved in Lean (`Utf8.lean`, `RenderBytes.lean`).
- Spec: a text emptied by a right trim is not output and does not count as
  the last text for a later left trim; a text emptied by a left trim does (4.3.3).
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
