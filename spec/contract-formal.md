# Natsuzora Contract の形式仕様（Lean）

バージョン: 0.1

`spec/formal.md`（Natsuzora 本体）と同じ考え方を、Natsuzora Contract（`spec/contract.md`、`spec/contract-bnf.md`）に適用する。
対象は言語（パース、検証、2 世代記法の `current` と `next`）で、CLI（`extract`、`diff`、`apply`、`write`、`sync`）は含めない。

## 構成

`formal/Natsuzora/` の下にある。

| 層 | ファイル | 内容 |
|----|----------|------|
| 仕様 | `Spec/ContractTypes.lean` | 型 `Ty`、文書 `Doc`、トークン `Tok` |
|  | `Spec/ContractLex.lean` | 字句規則：`Lexes cs ts`（最長一致） |
|  | `Spec/ContractParse.lean` | 文法：`DocP ts d`。行の規則と、差分マーカーの 2 世代への畳み込み（`Fold`） |
|  | `Spec/ContractBnf.lean` | `contract-bnf.md` の文法の値（`Ex`、`Rule`）。`gen_bnf.rb` が、文法ブロックを書き出す |
|  | `Spec/ContractSyntax.lean` | 構文の形だけ（`TypeS`、`DocS` など）：`ContractParse.lean` の関係から、型と項目の畳み込み、重複と未定義の型の制約を除いたもの |
|  | `Spec/ContractRelaxed.lean` | 構文の関係（`ContractParse.lean` と同じ形）に、重複と未定義の型の制約を、導出の条件ではなく、最後の添字の命題 `cl` として集めたもの（`DocR`） |
|  | `Spec/ContractValidate.lean` | 検証：`Valid`（合う）、`Bad`（誤りの位置）、`ValidDoc`、世代の表（`available`、`bodyFor`、`forTarget`） |
| 実装 | `Contract/Lex.lean`、`Parse.lean`、`Validate.lean`、`Run.lean` | 実行できる参照実装（Rust、Ruby と同じ振る舞い）。`Worker/ContractMain.lean` が JSONL ワーカー |
| 証明 | `Contract/LexProofs.lean` | `lex_iff`：`lex cs = some ts ↔ Lexes cs ts` |
|  | `Contract/ParseProofs.lean` | `parse_iff`：`parseTokens ts = some d ↔ DocP ts d` |
|  | `Contract/ValidateProofs.lean` | `validate_correct`：検証が成功するのは `Valid` のときだけで、誤りの位置は `Bad` が許す位置 |
|  | `Contract/RefsProofs.lean` | `refsCheck_iff`：型参照の到達性の確認が、`RefsAvailable` と一致。`validateDoc_correct`：文書の検証が `ValidDoc` と一致 |
|  | `ContractBnfProofs.lean` | `contract_grammar_iff`：文法の値の言語は `DocS`。`docP_in_grammar`：仕様（`DocP`）の文は、すべて文法に合う |
|  | `ContractCleanProofs.lean` | `docP_iff_clean`：`DocP` は、ちょうど、`cl` が成り立つ `DocR`。`grammar_converse`：文法に合う文は、`cl` が成り立てば、仕様の文 |
|  | `Contract/Theorems.lean` | `contract_parse_correct`：スキーマ（文字の列）のパースは、字句規則と文法のとおり |

`Spec/` は、Natsuzora 本体と同じく、定義だけを置く（`check_spec.rb` が検査する）。

## 何が確かめられているか

| 対象 | 確かめ方 | 状態 |
|------|----------|------|
| 字句解析 | 証明（`lex_iff`） | 済み |
| パース（文字の列から文書まで） | 証明（`parse_iff`、`contract_parse_correct`） | 済み |
| 検証（`Valid`、`Bad`、`RefsAvailable`） | 証明（`validate_correct`、`refsCheck_iff`、`validateDoc_correct`） | 済み |
| Lean の参照実装と Rust、Ruby | 差分テスト（`spec/contract-difftest.md`） | 共有テストと生成した入力で一致 |
| 文法の値（`ContractBnf`） | 証明（`contract_grammar_iff`、`docP_in_grammar`）。文法の言語は、仕様（`DocP`）から、重複と未定義の型の制約を除いた言語（`DocS`）。逆向きも、条件 `cl`（重複がなく、型参照が定義済み）を使って証明した（`grammar_converse`）。さらに、文法から導出した文と、それを壊した文を、Lean ワーカーと照合（`check_contract_bnf.rb`） | 済み（照合は 9,000 件で一致） |
| 共有テストの強さ | 変異検査（`formal/mutation_contract.rb`）。実装の 1 か所を書き換えた Lean ワーカーを、共有テストが検出する | 62 件のうち 61 件を検出。1 件は到達できない（等価） |
| `spec/contract.md` と `Spec/`、共有テスト | 規則 ID の対応表（`gen_contract_rules.rb`） | 済み（20 件）。文法ブロックは、文法の値から生成する |

実装（Rust、Ruby）と Lean の参照実装は、共有テスト（`tests/contract/*.json`）と、生成した入力（`natsuzora-difftest`）で照合する。
Lean ワーカーは `lake build contract_worker` で作り、環境変数 `NATSUZORA_CONTRACT_DIFFTEST_LEAN_CMD` で第 3 の実装として加える。

## 位置づけ

`Spec/` の関係式は、`spec/contract.md` と `spec/contract-bnf.md` の規則を Lean で書き直したものである。
証明が済んだ範囲（字句規則、文法、検証）は、`Spec/` が、Lean の参照実装の振る舞いを保証する。
Rust と Ruby の実装は、差分テストで、この参照実装と突き合わせる。食い違いが見つかったときは、文書（`contract.md`）を正として、実装と `Spec/` を直す。

## 対象外

リソースの上限（`contract.md`、「リソースの上限」）は、形式仕様の対象外である。Lean の参照実装は上限を持たないので、上限を試す共有テストには `"lean": false` を付け、Lean ワーカーでは実行しない。

## 仕様の選択

実装を作る過程で、文書に書かれていなかった点を、次のように決めた。

- 末尾に余計なトークンがあるスキーマ（`}`、`]`）は、パースエラー。
- 型の位置で入力が終わる（`a:`）スキーマは、パースエラー。
- 次期世代の本体だけが参照する未定義の型も、パースエラー。
- フィールドは 1 行に 1 つ。ブロックを閉じる `}` は行の先頭に置く（`contract.md`、「フィールド区切り」）。

## 規則の対応表

規則 ID は、`spec/contract.md` の `<!-- rule: ID -->` の印で、`formal/contract_rules.rb` が、仕様の定義と共有テストに対応づける。
`formal/gen_contract_rules.rb` が、印の過不足、`Spec/` の定義の網羅、テスト名の実在を検査し、この表を書き出す。

<!-- rules:begin -->
| 規則 ID | 規則 | 仕様の定義 | 共有テスト（名前の一部） |
|---------|------|------------|--------------------------|
| `grammar` | 構文は、`contract-bnf.md` の文法（`Spec/ContractBnf.lean` の値）。文法の言語は、仕様から、重複と未定義の型の制約を除いたもの | `isTokRule` `TokRule` `litToks` `lookupRule` `MatchesT` `TypeS` `FieldS` `BlockS` `LinesS` `TypeDefS` `TypesS` `RootS` `DocS` | `two fields on one line`、`block on one line`、`an empty block`、`marked fields on their own lines` |
| `lex.encoding` | スキーマは有効な UTF-8。無効なら、パースエラー | （入口 `parseBytes`、証明の対象外） | `invalid UTF-8`、`valid UTF-8`、`byte order mark` |
| `lex.whitespace` | スペース、タブ、CR は読み飛ばす。改行は行の区切り | `Lexes` | `carriage returns` |
| `lex.identifier` | フィールド名は小文字、型名は大文字で始まる。続けて英数字とアンダースコア | `IsUpper` `IsLower` `IsIdChar` `Punct` | `identifier with an underscore`、`identifier with a zero`、`identifiers starting with z`、`type name starting with Z` |
| `lex.comment` | `#` から行末までがコメント | （入口 `parseBytes`、証明の対象外） | `comment after a field`、`comment line inside a block`、`comment on the last line` |
| `type.builtin` | 組み込み型は `string`、`integer`、`bool`、`scalar`。修飾子は `?`、`!` | `Builtin` `ModToks` `ScalarP` | `scalar type`、`integer type`、`bool type`、`nullable modifier`、`required modifier`、`unknown scalar type` |
| `type.array` | 配列は `[]` に、組み込み型、型名、またはブロックが続く | `TypeP` | `array of strings`、`array block`、`empty block` |
| `type.reference` | 型参照は、型定義の内容。型定義は循環してよい | `RefIn` `RefInProps` `Reach` `ReachProps` | `cyclic types`、`recursive type`、`type reference to a defined type` |
| `typedef` | 型定義は `type 型名 { ... }`。ルートのフィールドより前に置く | `TypeDefP` `TypesP` | `type defined after its use`、`type definition after a field`、`empty type definition` |
| `doc.unique-names` | 同じオブジェクトに、同じ名前のフィールドを書けない。型名も重複できない | `DocP` `Fold` `FoldR` `NamesNodup` `TypeR` `FieldR` `BlockR` `LinesR` `TypeDefR` `TypesR` `RootR` `DocR` | `duplicate root field`、`duplicate field in a block`、`duplicate type`、`duplicate field with different markers` |
| `doc.refs-defined` | 未定義の型を参照するスキーマは、パースエラー | `Doc.RefsDefined` | `undefined type reference`、`reference to an undefined type`、`next generation of a type refers to`、`next side of a changed field` |
| `layout.line` | フィールドは 1 行に 1 つ。ブロックの `}` は行の先頭 | `LineEnd` `LinesP` `BlockP` `RootP` | `two fields on one line`、`block on one line`、`closing brace on the line`、`empty block on two lines`、`no newline at the end`、`stray close brace` |
| `marker.fold` | 型定義とブロックの中のマーカーは、現行と次期の 2 世代に畳み込む | `Entry` `markToks` `Fold` `FieldP` `Entry.toField` | `marker inside a type`、`marker inside a block`、`marker inside an array block`、`unmarked type with a changed block` |
| `marker.changed` | `*` は `->` で左右の型を書く。`+`、`-` と型定義では使えない | （入口 `parseBytes`、証明の対象外） | `changed marker without arrow`、`arrow without a marker`、`changed marker on a type`、`added marker with arrow`、`double marker` |
| `validate.scalar` | 文字列、整数（安全な範囲）、真偽値、`scalar`。浮動小数点数は整数ではない。`!` は空文字列を許さない | `Valid` `safeMax` | `integer at the upper bound`、`integer above the bound`、`float is not an integer`、`scalar rejects a bool`、`required string rejects empty` |
| `validate.null` | null は、`?` の型だけが許す | （入口 `parseBytes`、証明の対象外） | `nullable accepts null`、`non-nullable rejects null`、`object field given null` |
| `validate.object` | オブジェクトのフィールドは、すべて必須。定義にないキーは無視する | `ValidProps` `Lookup` | `missing required field`、`extra keys are ignored`、`nested object valid` |
| `validate.array` | 配列の要素を、1 つずつ検証する | `ValidItems` | `array of strings valid`、`array element type mismatch`、`array element path` |
| `validate.error-position` | 誤りの位置は、`$`、`.キー`、`[添字]` の連なり | `Bad` `BadItems` `BadProps` | `missing field path`、`array element path`、`root must be an object` |
| `target.table` | `current` と `next` で、マーカーごとに、フィールドと型の有無と型が決まる | `Target` `TypeDoc.available` `TypeDoc.bodyFor` `FieldDoc.forTarget` `propsOfFields` `availableTypes` `lookupType` `ValidDoc` | `added field is ignored in current`、`removed field is ignored in next`、`changed field uses the new type in next`、`removed type used by a kept field` |
| `target.refs-available` | 検証する世代で使えない型を参照するときは、データによらず、検証の誤り（位置は `$`） | `RefsAvailable` | `added type used by a kept field in current`、`removed type used by a kept field in next`、`unavailable type that is not referenced`、`unavailable type referenced through another type` |
<!-- rules:end -->
