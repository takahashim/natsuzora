# Natsuzora Contract 差分テスト仕様

バージョン: 0.1

`spec/difftest.md`（Natsuzora 本体の差分テスト）と同じ考え方を、Natsuzora Contract（`.ntzc`、`spec/contract.md`）に適用する。
Rust 実装と Ruby 実装が、同じスキーマとデータから、同じ結果（同じ構造、または同じ種類のエラー）を返すことを、自動生成した入力で確かめる。
形式仕様（Lean）が加わったときは、同じプロトコルで、第 3 の実装として比べる。

## 対象

言語の範囲（パースと検証、2 世代記法の `current` と `next`）だけを比べる。`extract`、`diff`、`apply`、`write`、`check_template`、CLI は、
言語の仕様ではなくツールの挙動なので、対象外とする。

## 操作

| 操作 | 入力 | 実装の呼び出し |
|------|------|----------------|
| `parse` | スキーマの文字列 | 差分マーカーつきのパース（Rust: `parse_file_with_diff`、Ruby: `Parser#parse_file_with_diff`） |
| `validate` | スキーマの文字列、データ（JSON）、`target`（`current` か `next`、既定は `current`） | `parse` のあと、`validate_with_target` |

`data` を持つ要求は `validate`、持たない要求は `parse` である。

無効な UTF-8 のように、JSON の文字列で書けないスキーマのために、要求は `schema` の代わりに `schema_hex`（バイト列を 2 桁ずつの 16 進で書いた文字列）を持てる。
`schema_hex` があれば、`schema` より優先する。ワーカーは、バイト列をそのまま実装に渡し、無効な UTF-8 ならパースエラー（`ParseError`）を返す（`spec/contract.md`）。

## ワーカープロトコル（JSONL）

Natsuzora 本体と同じく、ワーカーは起動したまま、stdin から 1 行 1 要求を読み、stdout に 1 行 1 応答を書く。順序は一致させる。

```json
{"id": 1, "schema": "name: string"}
{"id": 2, "schema": "name: string", "data": {"name": "Alice"}, "target": "next"}
```

応答：

```json
{"id": 1, "ok": true, "document": {"types": {}, "fields": {"name": {"marker": null, "current": {"kind": "scalar", "type": "string"}, "next": null}}}}
{"id": 2, "ok": true}
{"id": 3, "ok": false, "error": "ParseError"}
{"id": 4, "ok": false, "error": "ValidationError", "path": "$.name"}
```

- `parse` の成功は `document`、`validate` の成功は `ok: true` だけを返す。
- 失敗は、正規化したエラーの種類（`ParseError`、`ValidationError`）を返す。`ValidationError` は、データ中の位置 `path`（`$`、`.キー`、`[添字]` の連なり）も返す。
  型の解決の失敗（未定義の型）のように、データの位置を持たないものは、`$` とする。
- メッセージ、行、列は比べない。
- ワーカーのクラッシュ、予期しない例外は、失敗ではなくハーネスエラーとして扱い、即座にテスト全体を失敗させる。

## 正規化した文書（`document`）

```
document ::= {"types": {型名: {"marker": M, "contract": C, "next": C | null}}, "fields": {フィールド名: {"marker": M, "current": C, "next": C | null}}}
M        ::= null | "added" | "removed" | "changed"
C        ::= {"kind": "scalar", "type": "string" | "integer" | "bool" | "scalar", "modifier": "nullable" | "required"}   （修飾子なしは "modifier" を省く）
           | {"kind": "object", "properties": {名前: C}, "required": [名前...]}                                   （空なら "required" を省く）
           | {"kind": "array", "items": C}
           | {"kind": "ref", "name": 型名}
```

比較では、オブジェクトのキーの順序を無視し、`required` は集合として（並べ替えて）扱う。

文書は、2 つの世代への射影で表す。型定義やブロックの中の差分マーカーは、パース時に世代ごとに畳み込み、文書には残らない（`spec/contract.md`、「差分マーカー」）。

- フィールドの `current` は、現行世代の型。ただし `marker` が `added` のフィールドは、存在するのは次期世代だけで、`current` に次期世代の型を持つ。
- フィールドの `next` は、`marker` が `changed` のときの、次期世代の型。`marker` がなく、ブロックの中のマーカーのために世代で型が違うときも、次期世代の型を持つ。ほかは `null`。
- 型定義の `contract` は、現行世代の本体（`added` の型は、次期世代の本体）。`next` は、`marker` がなく、本体の中のマーカーのために世代で本体が違うときの、次期世代の本体。ほかは `null`。

## 比較規則

2 つの結果が、次のすべてで一致するとき、一致とする。

- 結果の種類（`document`、検証の成功、`ParseError`、`ValidationError`）。
- `document` は、正規化した JSON の等価。
- `ValidationError` は、`path` の等価。

共有テストの `"lean": false` は、Lean ワーカーでは実行しない印である（リソースの上限を試すもの。`contract.md`、「リソースの上限」）。

## 入力の出どころ

| 出どころ | 内容 | 目的 |
|----------|------|------|
| 共有テスト `tests/contract/*.json` | 人が書いた例 | 仕様の代表点を固定する。各実装と、期待との一致を確かめる |
| 生成器 | スキーマ（型定義、フィールド、配列、ブロック、マーカー）と、それに合わせた、または少し壊したデータ。スキーマの文字列を少し壊した入力 | 入力空間を広く探索する |
| JSONL | `NATSUZORA_CONTRACT_DIFFTEST_CASES` が指すファイルの要求 | 回帰と、文法の値から導出した文（`formal/check_contract_bnf.rb --dump FILE` が書き出す） |

## 実行

```bash
cd rust
cargo test -p natsuzora-difftest --test contract_differential
# 環境変数
#   NATSUZORA_CONTRACT_DIFFTEST_RUBY_CMD   Ruby ワーカーの起動コマンド（空白区切り、リポジトリのルートで実行）
#   NATSUZORA_CONTRACT_DIFFTEST_LEAN_CMD   Lean ワーカー（あれば、第 3 の実装として比べる）。
#                                          cd formal && lake build contract_worker のあと、formal/.lake/build/bin/contract_worker
#   NATSUZORA_CONTRACT_DIFFTEST_CASES      JSONL のケース
#   PROPTEST_CASES                          生成器のケース数
```
