/**
 * Tree-sitter grammar for Natsuzora template language v4.2
 *
 * This grammar is for syntax highlighting, so it is more lenient than
 * spec/bnf.md: reserved words are accepted as identifiers (variables, include argument
 * names), duplicate include arguments are not checked, and the bytes are not
 * checked to be valid UTF-8 (spec 2.0). Trim (spec 4.3) and the evaluation
 * rules do not affect the syntax, so they are not in the grammar.
 *
 * `ruby check_shared.rb` parses every template of tests/*.json: all templates
 * that the spec accepts parse without ERROR, and every syntax error of the spec
 * is rejected except for the lenient cases above.
 *
 * Changes from v2.0:
 * - Variable modifiers: {[ name? ]} (nullable), {[ name! ]} (required)
 * - Unsecure output: {[!unsecure path ]} (inline form)
 *   Note: the block form ({[#unsecure]}...{[/unsecure]}) was dropped; only
 *   the inline form is supported.
 * - Include: {[!include /path key=value ]} (! prefix instead of >)
 * - Comment: {[% ... ]} uses % prefix (unambiguous, handled inline)
 * - Each: {[#each items as item]} only; the legacy `, idx` index variant
 *   was dropped.
 */

module.exports = grammar({
  name: 'natsuzora',

  extras: _ => [],

  conflicts: $ => [
    [$.else_clause],
    [$.include_args],
  ],

  rules: {
    template: $ => repeat($._node),

    _node: $ => choice(
      $.comment,
      $.delimiter_escape,
      $.if_block,
      $.unless_block,
      $.each_block,
      $.unsecure_output,
      $.include,
      $.variable,
      $.text,
    ),

    // Text content: anything that's not {[
    // Uses repeat1 pattern for proper tree-sitter GLR parsing
    // prec(-1) ensures tag_open '{[' is tried before single '{'
    text: $ => prec(-1, repeat1($._text_char)),

    _text_char: _ => choice(
      /[^{\]]+/,      // Characters except { and ]
      '{',            // Single { (GLR prefers {[ as tag_open due to prec)
      ']',            // Single ] (GLR prefers ]} as tag_close due to prec)
    ),

    // Variable: {[ path ]} or {[ path? ]} or {[ path! ]}
    variable: $ => seq(
      $.tag_open,
      optional($._ws),
      $.path,
      optional($.modifier),
      optional($._ws),
      $.tag_close,
    ),

    // Variable modifier: ? (nullable) or ! (required)
    modifier: _ => choice('?', '!'),

    // If block: {[#if expr]} ... {[#else]} ... {[/if]}
    if_block: $ => seq(
      $.if_open,
      repeat($._node),
      optional($.else_clause),
      $.if_close,
    ),

    if_open: $ => seq(
      $.tag_open,
      '#',
      optional($._ws),
      'if',
      $._ws,
      $.path,
      optional($._ws),
      $.tag_close,
    ),

    if_close: $ => seq(
      $.tag_open,
      '/',
      optional($._ws),
      'if',
      optional($._ws),
      $.tag_close,
    ),

    else_clause: $ => seq(
      $.else_open,
      repeat($._node),
    ),

    else_open: $ => seq(
      $.tag_open,
      '#',
      optional($._ws),
      'else',
      optional($._ws),
      $.tag_close,
    ),

    // Unless block: {[#unless expr]} ... {[/unless]}
    unless_block: $ => seq(
      $.unless_open,
      repeat($._node),
      $.unless_close,
    ),

    unless_open: $ => seq(
      $.tag_open,
      '#',
      optional($._ws),
      'unless',
      $._ws,
      $.path,
      optional($._ws),
      $.tag_close,
    ),

    unless_close: $ => seq(
      $.tag_open,
      '/',
      optional($._ws),
      'unless',
      optional($._ws),
      $.tag_close,
    ),

    // Each block: {[#each expr as item]} ... {[/each]}
    each_block: $ => seq(
      $.each_open,
      repeat($._node),
      $.each_close,
    ),

    each_open: $ => seq(
      $.tag_open,
      '#',
      optional($._ws),
      'each',
      $._ws,
      $.path,
      $._ws,
      'as',
      $._ws,
      $.identifier,
      optional($._ws),
      $.tag_close,
    ),

    each_close: $ => seq(
      $.tag_open,
      '/',
      optional($._ws),
      'each',
      optional($._ws),
      $.tag_close,
    ),

    // Unsecure output (inline): {[!unsecure path ]}
    unsecure_output: $ => seq(
      $.tag_open,
      '!',
      'unsecure',
      $._ws,
      $.path,
      optional($._ws),
      $.tag_close,
    ),

    // Include: {[!include /path/to/partial key=value]}
    include: $ => seq(
      $.tag_open,
      '!',
      'include',
      $._ws,
      $.include_name,
      optional($.include_args),
      optional($._ws),
      $.tag_close,
    ),

    include_args: $ => repeat1(seq(
      $._ws,
      $.include_arg,
    )),

    include_arg: $ => seq(
      $.identifier,
      optional($._ws),
      '=',
      optional($._ws),
      $.path,
    ),

    // Delimiter escape: {[{]} outputs literal {[
    delimiter_escape: _ => '{[{]}',

    // Tag open/close with optional whitespace control
    tag_open: _ => token(choice('{[', '{[-')),
    tag_close: _ => token(choice(']}', '-]}')),

    // Path: identifier.identifier.identifier
    path: $ => seq(
      $.identifier,
      repeat(seq('.', $.identifier)),
    ),

    // Identifier
    identifier: _ => /[A-Za-z][A-Za-z0-9_]*/,

    // Include name: /path/to/partial
    // Each segment must start with a letter (not digit or underscore)
    include_name: _ => /\/[A-Za-z][A-Za-z0-9_]*(\/[A-Za-z][A-Za-z0-9_]*)*/,

    // Comment: {[% ... ]} - % prefix is unambiguous, no external scanner needed
    // Content is raw-scanned to the first `]}` (spec 4.5.4); the trailing
    // `]*` allows content ending with a lone `]` (e.g. `{[%a]]}`).
    comment: _ => token(
      seq(
        choice('{[-', '{['),
        '%',
        /([^\]]|\]+[^}\]])*\]*/,
        choice('-]}', ']}'),
      )
    ),

    // Whitespace (inside tags)
    _ws: _ => /[ \t\r\n]+/,
  },
});
