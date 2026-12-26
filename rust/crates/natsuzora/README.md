# natsuzora

A minimal, display-only template language for safe HTML generation.

## Features

- HTML-escaped by default; only `{[!unsecure ... ]}` outputs raw HTML.
- An interpolation is checked against where it is output, read as HTML: in a
  place where escaping does not stop data from running script (`onclick`, a
  `javascript:` URL, ...), it is an error.
- Deterministic — templates cannot access globals or perform arbitrary I/O.
- `include` resolution rooted at a configured directory; symlinks and
  `..` paths are rejected.
- Circular includes are rejected.

## Example

```rust
use serde_json::json;

let html = natsuzora::render(
    "Hello, {[ name ]}!",
    &json!({"name": "World"}),
).unwrap();
assert_eq!(html, "Hello, World!");
```

`{[!unsecure ... ]}` must only be used for trusted HTML fragments:

```rust
use serde_json::json;

let html = natsuzora::render(
    "{[!unsecure trusted_html ]}",
    &json!({"trusted_html": "<strong>OK</strong>"}),
).unwrap();
assert_eq!(html, "<strong>OK</strong>");
```

A template is parsed once and rendered many times. With includes, the
templates share one `Partials`, which reads and parses each partial once
and keeps it:

```rust,ignore
use natsuzora::{Partials, Template};
use serde_json::json;

let partials = Partials::new("templates/shared")?;
let page = Template::parse("{[!include /components/header ]}")?.with_partials(&partials);
let html = page.render(&json!({}))?;
```

`/components/header` resolves under the include root as
`components/_header.ntzr`. A kept partial is not read again when the file
changes; make a new `Partials` to see the change. `Template` is
`Send + Sync`, so pages can render in parallel.

## Output contexts

Escaping does not make every place in HTML safe. A value in `onclick`, a
`javascript:` URL in `href`, an attribute value without quotes and the
contents of `script` can run script whatever is escaped. So the template text
is read as HTML before anything is evaluated, and the place of each
`{[ x ]}` is decided from the template alone (spec 4.7). An interpolation
where data could run script is a `NatsuzoraError::ContextError`:

```rust
use natsuzora::{NatsuzoraError, Template};
use serde_json::json;

// Refused by `parse`, whatever the data, and even in a branch not taken.
for source in [
    "<a onclick=\"{[ x ]}\">",
    "<input value={[ x ]}>",
    "<script>var v = \"{[ x ]}\";</script>",
    "<!-- {[ x ]} -->",
] {
    assert!(matches!(Template::parse(source), Err(NatsuzoraError::ContextError { .. })));
}

// The value at the head of a URL attribute is checked when it is rendered.
let link = Template::parse("<a href=\"{[ url ]}\">").unwrap();
assert!(link.render(&json!({"url": "https://example.com/"})).is_ok());
assert!(link.render(&json!({"url": "/cards/1.html"})).is_ok());
assert!(matches!(
    link.render(&json!({"url": "javascript:alert(1)"})),
    Err(NatsuzoraError::ContextError { .. })
));
```

- From the template alone: an interpolation inside a tag but not in a quoted
  attribute value, in an `on...` attribute, `srcdoc`, `script src`, `base
  href`, the contents of `script` and `style`, or an HTML comment.
- From the value, at rendering: a value at the head of a URL attribute
  (`href`, `src`, `action`, ...) must be a relative URL or use `http`,
  `https`, `mailto` or `tel`; a value in `style` may hold only ASCII letters
  and digits, space and `# % . , - _`.

Data for a script goes in a `data-` attribute (`<button data-id="{[ id ]}">`),
which the script reads.

The rules are fixed. A `Policy` can forbid interpolation in more attributes
(those a client-side framework evaluates), and can name `data-` attributes
whose names are a script attribute's (`data-to`, `data-on...`) so that they
are not read as one; it cannot loosen anything else.

```rust
use natsuzora::{Policy, Template};

let policy = Policy::default().forbid_prefix("x-on:");
assert!(Template::parse_with_policy("<a x-on:click=\"{[ s ]}\">", &policy).is_err());
```

The check is for a trusted author's mistakes and data that is not trusted.
What it covers, and what it assumes of the browser and the page, is in
"想定する脅威" of spec 4.7.

## Checked templates (no `unsecure` anywhere)

`Template::parse_checked` (and `render_checked`) refuses a template that has
`{[!unsecure ... ]}` output anywhere, including in branches that may not be
taken. A `CheckedTemplate` refuses to render if a partial it can reach has
any; the partials are audited before anything is evaluated. Use it for a
template that people edit:

```rust,ignore
use natsuzora::{Partials, Template};
use serde_json::json;

let partials = Partials::new("templates/shared")?;
let page = Template::parse_checked("{[!include /components/header ]}")?
    .with_partials(&partials);
let html = page.render(&json!({ "name": "<Alice>" }))?;
```

Then every `<`, `>`, `"` and `'` in the output was written in the template or
in a partial; none comes from the data. (Text written in a template is
trusted: it is output as it is.) This is proved for the code that runs; see
the next section.

## Verified core

Parsing and rendering are done by [`natsuzora-core`](../natsuzora-core/README.md),
which is checked with Verus against the formal specification in `formal/`:
what the lexer, the parser and the evaluator do is proved equal to the
specification for every template and every input. The core does not know
line numbers or names in messages: the AST with locations (`Template::ast`)
is built from what the core parsed (the places are not part of what is
proved, and are compared with the old parser's by the differential tests),
syntax errors are explained from the tag the core rejected, and the details
of a runtime error are made from where the core says it failed (the node, the
names visible there, the `include`s being evaluated; the kind of the error is
the core's and proved, where it happened is not).

## Syntax overview

```ntzr
{[ user.name ]}              variable, HTML-escaped
{[ user.name? ]}             nullable modifier
{[ user.name! ]}             required modifier
{[#if cond]}...{[#else]}...{[/if]}
{[#unless cond]}...{[/unless]}
{[#each items as item]}...{[/each]}
{[!unsecure trusted_html ]}  raw output
{[!include /partial key=val ]}
{[% comment ]}
```

The full language specification lives in
[`spec/spec.md`](https://github.com/takahashim/natsuzora/blob/main/spec/spec.md).

## License

MIT
