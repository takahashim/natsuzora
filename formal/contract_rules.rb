# frozen_string_literal: true

# Contract の規則の表：規則 ID（`spec/contract.md` の `<!-- rule: ID -->`）ごとに、仕様（`Spec/Contract*.lean`）の定義と、
# 共有テスト（`tests/contract/*.json`）の名前（の一部）を対応づける。`gen_contract_rules.rb` が、この表を検査し、
# `spec/contract-formal.md` の対応表を書き出す。

# [id, 規則, 仕様の定義, テスト名の一部]
CONTRACT_RULES = [
  ['grammar', '構文は、`contract-bnf.md` の文法（`Spec/ContractBnf.lean` の値）。文法の言語は、仕様から、重複と未定義の型の制約を除いたもの',
   %w[isTokRule TokRule litToks lookupRule MatchesT TypeS FieldS BlockS LinesS TypeDefS TypesS RootS DocS],
   ['two fields on one line', 'block on one line', 'an empty block', 'marked fields on their own lines']],
  ['lex.encoding', 'スキーマは有効な UTF-8。無効なら、パースエラー', %w[], ['invalid UTF-8', 'valid UTF-8', 'byte order mark']],
  ['lex.whitespace', 'スペース、タブ、CR は読み飛ばす。改行は行の区切り', %w[Lexes], ['carriage returns']],
  ['lex.identifier', 'フィールド名は小文字、型名は大文字で始まる。続けて英数字とアンダースコア', %w[IsUpper IsLower IsIdChar Punct],
   ['identifier with an underscore', 'identifier with a zero', 'identifiers starting with z', 'type name starting with Z']],
  ['lex.comment', '`#` から行末までがコメント', %w[], ['comment after a field', 'comment line inside a block', 'comment on the last line']],
  ['type.builtin', '組み込み型は `string`、`integer`、`bool`、`scalar`。修飾子は `?`、`!`', %w[Builtin ModToks ScalarP],
   ['scalar type', 'integer type', 'bool type', 'nullable modifier', 'required modifier', 'unknown scalar type']],
  ['type.array', '配列は `[]` に、組み込み型、型名、またはブロックが続く', %w[TypeP], ['array of strings', 'array block', 'empty block']],
  ['type.reference', '型参照は、型定義の内容。型定義は循環してよい', %w[RefIn RefInProps Reach ReachProps], ['cyclic types', 'recursive type', 'type reference to a defined type']],
  ['typedef', '型定義は `type 型名 { ... }`。ルートのフィールドより前に置く', %w[TypeDefP TypesP], ['type defined after its use', 'type definition after a field', 'empty type definition']],
  ['doc.unique-names', '同じオブジェクトに、同じ名前のフィールドを書けない。型名も重複できない', %w[DocP Fold FoldR NamesNodup TypeR FieldR BlockR LinesR TypeDefR TypesR RootR DocR],
   ['duplicate root field', 'duplicate field in a block', 'duplicate type', 'duplicate field with different markers']],
  ['doc.refs-defined', '未定義の型を参照するスキーマは、パースエラー', %w[Doc.RefsDefined], ['undefined type reference', 'reference to an undefined type', 'next generation of a type refers to', 'next side of a changed field']],
  ['layout.line', 'フィールドは 1 行に 1 つ。ブロックの `}` は行の先頭', %w[LineEnd LinesP BlockP RootP],
   ['two fields on one line', 'block on one line', 'closing brace on the line', 'empty block on two lines', 'no newline at the end', 'stray close brace']],
  ['marker.fold', '型定義とブロックの中のマーカーは、現行と次期の 2 世代に畳み込む', %w[Entry markToks Fold FieldP Entry.toField],
   ['marker inside a type', 'marker inside a block', 'marker inside an array block', 'unmarked type with a changed block']],
  ['marker.changed', '`*` は `->` で左右の型を書く。`+`、`-` と型定義では使えない', %w[],
   ['changed marker without arrow', 'arrow without a marker', 'changed marker on a type', 'added marker with arrow', 'double marker']],
  ['validate.scalar', '文字列、整数（安全な範囲）、真偽値、`scalar`。浮動小数点数は整数ではない。`!` は空文字列を許さない', %w[Valid safeMax],
   ['integer at the upper bound', 'integer above the bound', 'float is not an integer', 'scalar rejects a bool', 'required string rejects empty']],
  ['validate.null', 'null は、`?` の型だけが許す', %w[], ['nullable accepts null', 'non-nullable rejects null', 'object field given null']],
  ['validate.object', 'オブジェクトのフィールドは、すべて必須。定義にないキーは無視する', %w[ValidProps Lookup], ['missing required field', 'extra keys are ignored', 'nested object valid']],
  ['validate.array', '配列の要素を、1 つずつ検証する', %w[ValidItems], ['array of strings valid', 'array element type mismatch', 'array element path']],
  ['validate.error-position', '誤りの位置は、`$`、`.キー`、`[添字]` の連なり', %w[Bad BadItems BadProps], ['missing field path', 'array element path', 'root must be an object']],
  ['target.table', '`current` と `next` で、マーカーごとに、フィールドと型の有無と型が決まる',
   %w[Target TypeDoc.available TypeDoc.bodyFor FieldDoc.forTarget propsOfFields availableTypes lookupType ValidDoc],
   ['added field is ignored in current', 'removed field is ignored in next', 'changed field uses the new type in next', 'removed type used by a kept field']],
  ['target.refs-available', '検証する世代で使えない型を参照するときは、データによらず、検証の誤り（位置は `$`）', %w[RefsAvailable],
   ['added type used by a kept field in current', 'removed type used by a kept field in next', 'unavailable type that is not referenced', 'unavailable type referenced through another type']]
].freeze

# 仕様の定義のうち、どの規則の行にも書かない（語彙。型と、補助）
CONTRACT_VOCAB = %w[Scalar Modifier Marker Ty Props FieldDoc TypeDoc Doc Target Tok Props.names contractRules].freeze
