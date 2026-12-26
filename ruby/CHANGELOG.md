# Changelog

## 0.7.0

### Added
- **Breaking.** `Natsuzora::ContextError`: the place of each interpolation
  is decided from the template text before evaluation (spec 4.7). Inside a
  tag but not in a quoted attribute value, in `on...` attributes, `srcdoc`,
  `script src`, `base href`, `script` and `style` contents and HTML comments,
  and `unsecure` or `include` outside text, it is an error whatever the data.
  A value at the head of a URL attribute must be relative or use `http`,
  `https`, `mailto` or `tel`; a value in `style` may hold only ASCII letters
  and digits, space and `# % . , - _`. Tags inside `noscript` are checked like
  any other (its contents are not read as raw text). The rules are fixed.
- A `ContextError` says why: the attribute or the place, and for a refused URL or
  `style` value only the scheme or the one rejected character.
- `allowed_data:` of `Natsuzora::Policy` names `data-` attributes (`data-to`,
  `data-from`, `data-by`, `data-values`, `data-on...`) that are not read as script
  attributes (spec.md 4.7.7).
- `Natsuzora::Policy` and the `policy:` keyword of `Natsuzora.render` and
  `Natsuzora.parse` (spec 4.7.7): forbid interpolation in more attributes, by
  name (`forbidden_attrs:`) or by prefix (`forbidden_prefixes:`).

### Fixed
- The parser no longer uses the Ruby stack for nested blocks: a template nested
  a few thousand levels deep (about 2,000 and more) was a `SystemStackError`
  from the parser. It parses at any depth, and the renderer's depth limit
  (`MAX_RENDER_DEPTH`, 1024) is a `RenderError` for what is deeper than that.
- The gem's homepage, source and changelog links are the repository's
  (`takahashim/natsuzora`); they pointed to a repository that does not exist.

### Changed
- **Breaking for a host that passes values the language does not have.** The
  check of the input data (spec 3.2) refused only floats, integers out of
  range and invalid UTF-8. It now refuses, with a `TypeError`, every value
  that is not nil, true, false, an Integer, a Float, a String, an Array or a
  Hash, wherever it is in the data and whether or not a template reads it: a
  Symbol, Date, Time (`ActiveSupport::TimeWithZone`), Rational, BigDecimal,
  Proc, a record, any other object, and a Hash key that is not a String or a
  Symbol. Before, they passed unless a template printed them. Turn them into
  an Integer or a String before rendering.
- A Symbol key and a String key that are the same key (`{ a: 1, 'a' => 2 }`)
  are a `TypeError`: one of them was dropped, the later one winning.

### Changed
- The gem has the version number of the Rust crates (the changelog of the
  repository, `CHANGELOG.md`, is for both), and the two are released
  together. The Rust implementation now parses and renders with a core that is
  proved equal to the Lean specification (`formal/`); this gem is checked
  against that implementation, and against the Lean worker, by the
  differential tests.

## 0.6.0

### Changed
- Error columns count characters, not bytes (spec section 6.1), as the Rust
  implementation does. The end of the input is the position after its last
  character.
- Tokens and AST nodes keep a byte offset; the line and column are found only
  when an error asks for them. Tokens are read from `lexer_kit` in one call
  (`CompiledProgram#lowlevel_all`), and tokens of a fixed text share one String.
  Parsing takes about three quarters of the time it did.
- `Token.new(type, value, offset, source_map)` replaces
  `Token.new(type, value, line:, column:)`. `Token#line` and `#column` remain.
- Needs `lexer_kit` 0.9 (`~> 0.9.0`) and Ruby 3.3 or later, as `lexer_kit`
  does.

### Fixed
- A `-` inside a tag other than right after `{[` or right before `]}`
  (`{[ a- ]}`) was dropped, and the tag accepted; it is a `LexerError`.
- The position of EOF was off after text with the `{[{]}` escape.
- An unexpected non-ASCII character is shown whole in the message, not as one
  byte.

## 0.5.0

### Changed
- Spec v4.2. Templates and partials must be valid UTF-8 (RFC 3629);
  otherwise `ParseError` (`LexerError`), checked in `Lexer` before lexing. The
  bytes are read as UTF-8 whatever encoding the string declares.
- Strings and object keys in the input data must be valid UTF-8; otherwise
  `TypeError` (`Payload`).
- `lexer_kit` is now `~> 0.8.0` (the precompiled lexers in `data/lexers/*.lkt1`
  are built with 0.8 and older formats cannot be read).

### Fixed
- An include name segment that is a reserved word (`/true`, `/include`, ...)
  is now a `ParseError` (reserved word), as `bnf.md` requires.
- A tag that never closes at the end of the input (`{[`, `{[-`) is a
  `LexerError`.

## 0.4.1

### Added
- `exe/natsuzora-difftest-worker`: JSONL worker for the
  cross-implementation differential tests (`spec/difftest.md`).

### Changed
- Comment content is raw-scanned to the first `]}`; any characters are
  now allowed inside `{[% ... ]}`.
- `LexerError` is now a subclass of `ParseError`; the parser raises
  `ParseError` for include-path violations.
- Requires `lexer_kit` >= 0.6.1.

## 0.4.0

### Added
- `Natsuzora::Contract` namespace which absorbs the formerly separate `subaru` gem.
  Provides parsing of `.ntzc` contract notation and validation of JSON data
  against contracts. Two-generation diff markers (`+`, `-`, `*`) are supported.
- Module-level helpers: `Natsuzora::Contract.parse(input)`,
  `Natsuzora::Contract.parse_file(input)`,
  `Natsuzora::Contract.parse_file_with_diff(input)`,
  `Natsuzora::Contract.validate(contract, data)`,
  `Natsuzora::Contract.validate_with_target(document, data, target:)`.
- Contract AST nodes are grouped under `Natsuzora::Contract::AST::`
  (`Any`, `Scalar`, `Record`, `List`, `Ref`, with `Node` as the abstract
  base). `Natsuzora::Contract::AST.from_h(hash)` rebuilds an AST tree
  from its hash representation.
- `Natsuzora::Contract::TypeRefResolver` walks an AST tree replacing
  `AST::Ref` nodes with concrete contracts; configurable via
  `on_missing` / `on_unavailable` / `on_cyclic` callbacks. Cyclic type
  references (e.g. `type A { ref: B }; type B { ref: A }`) raise via
  `on_cyclic` instead of recursing forever.
- Resource limits to bound pathological input:
  - `Natsuzora::Renderer::MAX_RENDER_DEPTH` (1024) — caps recursion
    through nested `{[#if]}` / `{[#each]}` / `{[!include]}` blocks.
  - `Natsuzora::Renderer::MAX_OUTPUT_BYTES` (50 MiB) — caps the
    rendered output size, checked per `{[#each]}` iteration.
  - `Natsuzora::Contract::Validator::MAX_VALIDATE_DEPTH` (64) — caps
    nesting depth of validated data trees.
  Exceeding any limit raises `Natsuzora::RenderError` or
  `Natsuzora::Contract::ValidationError` with a descriptive message.
- Shared JSON tests under `tests/contract/` for cross-language parity with
  the Rust `natsuzora-contract` crate.
- `Natsuzora::Payload` class wrapping render input data. The class
  encapsulates the boundary between untrusted host data and Natsuzora's
  internal value space (Symbol→String key adaptation, whole-number
  Float→Integer coercion, plus type/range validation).
- `Natsuzora::DataNormalizable` mixin providing `normalize_data(data)` for
  pure data adaptation (no exceptions raised).
- `Natsuzora::Validator.validate_data!(data)` for asserting that a
  prepared value conforms to the Natsuzora type system.

### Changed
- **Breaking** (pre-1.0): `Natsuzora::Template#render` now accepts a
  `Natsuzora::Payload` instead of a raw `Hash`. The top-level facade
  `Natsuzora.render(source, data, ...)` is unchanged and wraps `data` in a
  Payload internally; only callers that construct a `Template` directly
  via `Natsuzora.parse` need to update.

  ```ruby
  # Before
  template = Natsuzora.parse(source)
  template.render(hash)

  # After
  template = Natsuzora.parse(source)
  template.render(Natsuzora::Payload.new(hash))
  ```

## 0.2.0

Initial release of the natsuzora template language.
