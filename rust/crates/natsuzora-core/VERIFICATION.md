# What is verified, and how it meets the Lean development

`natsuzora-core` is proved with Verus; `formal/` is proved with Lean 4. They
are two developments about one language, so it matters where they meet and
where they do not. This is the account.

## The shape of the argument

```
Lean:   RenderSpec (relations, Spec/)  <=proved=>  Lean functions (render, tokenize, applyTrim, parse)
                                                          ^
                                                          | port, read line by line, and compared by the
                                                          | differential tests (Lean worker)
                                                          v
Verus:  specification functions (lex, apply_trim, parse_tag, eval_nodes ...)  <=proved=>  Rust code that runs
```

- **Verus proves the right-hand arrow** for every layer: the Rust code is
  equal to the specification functions, for every input.
- **Lean proves the left-hand arrow**: its functions are equal to the relations
  of `Spec/`, which are normative.
- **The middle arrow is a port of the Lean functions into Verus**, not a proof.
  It is checked by reading and by the differential tests (Rust, Ruby and the
  Lean worker agree on 20,000 to 50,000 generated and random cases, and on the
  shared tests). Where it can be proved cheaply, it is (below).

So a Verus proof is a proof about the code against the Lean *functions*, and the
Lean proofs carry that to the Lean *relations* only if the port is faithful.

## Lean's theorems (`Theorems.lean`) and their Verus counterpart

| Lean | Verus | Status |
|---|---|---|
| `render_correct` (`render = o ↔ RenderSpec`) | `api::render_source` ensures; the specification functions | Rust = functions: **proved**. Functions = `RenderSpec`: port, tests |
| `render_bytes_correct` | `api::render_bytes` ensures, with `decode_exec` | **proved**, given the standard library's UTF-8 check (trusted) |
| `tokenize_correct` (`tokenize = ok ↔ WFToks ∧ unlex = src`) | `proofs::lexrel::lex_sound` | the **⇒ half proved**: what the lexer returns is well formed and writes back to the source. The ⇐ half (no other token list, and failure only where none exists) is not |
| `trim_correct` (`applyTrim = items ↔ TrimRel`) | `proofs::trimrel::apply_trim_tags` | only that the **tags are kept, in order**. The equality with the two scans of `TrimRel` is not proved |
| `parse_correct` (`parse = some ↔ Derives`) | — | not proved. The port of `parseTag` and `PState` is checked by tests |
| `render_deterministic`, `render_total` | the specification is a total function | by construction |
| `render_xss_safe` | `proofs::xss::xss_nodes`, and for the code that runs `audit::render_checked` | **proved** |
| `render_provenance`, `render_provenance_safe` | `proofs::prov::prov_node`, `prov_nodes`, `prov_each_all` and the `_safe` ones (`prov_node_safe`, `prov_nodes_safe`, `prov_each_safe`): Lean's statement for each kind of judgment | **proved**, for the specification |
| `literal_output` | `proofs::literal::literal_output` (with `literal_loads`, `literal_eval`) | **proved**: through the lexer, the trimming, the parser and the evaluation |
| `render_output_safe`, `render_trace_safe`, `url_scheme_sound` (where the data in the output stands; the scheme of a URL value; the characters of a `style` value) | — | **not proved in Verus**; proved in Lean for the specification functions of the output context (`Spec/Html.lean`). `html.rs` is a port of those functions, and the code that runs is proved equal to the port (`analyze_one`, `check_ok_exec`, ...): so the theorem holds for the code only if the port is faithful, which the shared tests (`tests/context.json`) and the differential tests check |
| `render_context_data_independent` (a context error does not depend on the data) | `html::analyze_nodes` takes no data | by construction |
| `bnf_language_eq` (the grammar of `bnf.md` accepts what the rules of `Spec/` accept) | — | **not proved** (about 2,700 lines in Lean). Checked on every string of 8 characters up to length 6 (299,593) and every run of 18 tag pieces up to length 5 (2,000,719), against the Lean worker (`every_short_string_agrees_with_lean`, ignored by default) |

## Lean's properties of the evaluation (`SemanticsProperties.lean`)

Ported in `proofs/props.rs`, as proofs about the specification functions:
`eval_first_error`, `evalNodes_cons_inv` (`eval_nodes_cons`),
`evalNodes_append` (`eval_nodes_append`), `if_unless_dual`, `each_first_error`,
`include_arg_wins`, `include_caller_visible`, `render_parse_error_cases`,
`render_data_error`, `render_eval_error`. Not ported: `evalNodes_deterministic`
and `renderSpec_total` (functions), `evalNodes_texts`.

Lean's `remaining` (the measure the evaluation recurses on, `Proofs.lean`) and
`remaining_lt` are ported (`eval::remaining`, `lemma_remaining_lt`); the
specification has no case beyond Lean's.

## The specification, rule by rule

`Spec/Eval.lean` is a relation with one rule per case; the Verus specification
is a function with one case per rule. Read side by side:

| Lean rule(s) | Verus (`eval/spec.rs`) |
|---|---|
| `text` | `eval_node` `Text` |
| `var_unresolved`, `var_ok`, `var_stringify_error` | `Var`: `resolve`, then `stringify`, then `escape_seq` |
| `unsecure_*` | `Unsecure`: `resolve`, then `plain` |
| `if_unresolved`, `if_then`, `if_else`, `if_empty` | `If` |
| `unless_*` | `Unless` |
| `each_unresolved`, `each_not_array`, `each_items` | `Each` |
| `each_nil`, `each_shadow`, `each_cons_ok`, `_head_error`, `_tail_error` | `eval_each` (an accumulator: the first error stops it) |
| `include_cycle`, `include_missing`, `include_syntax`, `include_args_error`, `include_ok` | `Include`, in that order |
| `nodes_nil`, `nodes_cons_ok`, `_head_error`, `_tail_error` | `eval_nodes` |

`Spec/Prim.lean`: `TruthySpec` → `truthy`; `StringifySpec` → `stringify`;
`PlainSpec` → `plain`; `DecInt` → `text::dec_int`; `EscapeList` →
`text::escape_seq`; `ValueOk`/`RootOk` → `data::value_ok`/`root_ok`; `Find`,
`LookupIn`, `WalkSpec`, `ResolveSpec`, `BindsSpec`, `ArgsSpec` → `find`,
`lookup`, `walk`, `resolve`, `binds`, `eval_args`. `Spec/Render.lean`:
`RenderSpec`'s three rules → `api::render_source`'s ensures, in the same order
(a template that does not read, then bad data, then the evaluation).

## What was found by this review

- **A case that Lean does not have.** The first port stopped an `include`
  when the stack was as long as the list of partials, returning an include
  error, to make the recursion's measure well founded (the stack holds
  distinct names of listed partials, so the case cannot happen; this was argued,
  not proved). Fixed: the measure is now Lean's `remaining`, and the case is
  gone. The executable code lost the same check.
- **One place where the specification differs from Lean's, on trees the parser
  does not make, and how it is settled.** Lean keeps the arguments of an
  `include` as one scope, where the first of a repeated name wins; the
  specification here has one list of bindings, where the last wins. The parser
  refuses a repeated argument name (`Nodup`), so for every template that parses
  the two are the same. Rather than make the two agree on trees that cannot
  come from a template, the specification refuses them: an `include` that binds
  a name twice is a syntax error (`Parse`), the error the parser gives, before
  anything is looked up (`proofs::props::include_duplicate_args_error`; the executable
  code checks it first, `eval::args_distinct_exec`). So the specification
  has one case that Lean's does not (a tree Lean's `Eval` is never asked about),
  and it is an error, not a different answer.
- No other difference was found: the lexer, the trimming, the tag reader and
  the block matcher were read against `Lexer.lean` and `Parser.lean`, and the
  reserved words, the character classes and the error cases agree; the
  differential tests found none either.

## What is trusted

Verus and `vstd`; the standard library where a small function says what it
relies on (`api::decode_exec`, `block::string_of_vec`, and
`html::split_before`, `html::split_first`, which split the template text when
the output context is analysed); `serde_json` for
reading data (`json::from_serde`). See `README.md`.

## Not covered, and what would cover it

1. **The port of the lexer, trimming and parsing against the relations**
   (`tokenize` ⇐, `trim_correct`, `parse_correct`). Each is a development of
   its own in Lean (`LexProofs`, `TrimSpec`, `ParseTag`, 2,000 lines between
   them). Until then the differential tests are what carries it.
2. `bnf_language_eq`: the grammar of `bnf.md` as a language (a character-level
   EBNF) and its equality with the lexical rules and the grammar. It is the
   other side of the item above, and as large (`BnfLang`, `BnfForward`,
   `BnfDocProofs`: 2,700 lines). The exhaustive test above stands in for it.
3. `ValidUtf8` of Lean against `vstd`'s `valid_utf8` (both say RFC 3629; the
   two are not compared).
