# CLAUDE.md
## プロジェクト概要

Natsuzoraは「表示専用」のミニテンプレート言語で、Rust・Rubyの2実装を持つモノレポ。静的HTML生成とRailsプレビュー共有テンプレートに使用される。

## ディレクトリ構成

```
natsuzora/
├── spec/           # 言語仕様（spec.md v4.2, bnf.md）
├── tests/          # 共有テストケース（*.json）
├── rust/           # Rust実装
├── ruby/           # Ruby実装
├── formal/         # 形式仕様（Lean 4。spec/formal.md、Contract は spec/contract-formal.md）
└── tree-sitter/    # Tree-sitter文法（シンタックスハイライト用）
```

## コマンド

### Rust

```bash
cd rust
cargo build          # ビルド
cargo test           # テスト実行
cargo build --release # リリースビルド
cargo bench -p natsuzora --bench engine  # パースと描画のベンチマーク（komadome-rs のテンプレートと文脈。設計と記録は rust/docs/engine-design.md）
```

### Natsuzora Contract の差分テスト

```bash
cd rust
cargo test -p natsuzora-difftest --test contract_differential   # Rust と Ruby（と、あれば Lean）の照合。仕様は spec/contract-difftest.md
cargo run -q -p natsuzora-difftest --example contract_survey 3000  # 乖離の種類ごとの例を一覧する
# Lean ワーカー（formal/ で lake build contract_worker）を第 3 の実装に加える
NATSUZORA_CONTRACT_DIFFTEST_LEAN_CMD=formal/.lake/build/bin/contract_worker cargo test -p natsuzora-difftest --test contract_differential
```

### Ruby

```bash
cd ruby
bundle install       # 依存関係インストール
bundle exec rspec    # テスト実行
bundle exec rubocop  # Lint
```

### 形式仕様（Lean）

```bash
cd formal
./check.sh                  # 証明の検査（Lean を 1 つずつ作り、メモリを見張る。全体で約 15 秒、約 900 MB）
ruby gen_golden.rb          # golden.json から Natsuzora/RenderGolden.lean を書き出す（check.sh のあとに実行する）
ruby gen_golden.rb --shared # tests/*.json の全件を Natsuzora/Shared/*.lean に書き出す
ruby gen_spec_examples.rb   # spec/spec.md の例（正誤、ntzr-example）を Natsuzora/SpecAccepts.lean、SpecRender.lean に書き出す。--check で最新か確かめる
ruby gen_e5.rb              # spec/formal.md の E5 対応表（規則ごと）を書き出し、規則 ID（<!-- rule: ID -->）と Spec/ の網羅を検査する。Lean の定義の行や共有テストの名前が変わったら実行する
ruby gen_bnf.rb            # spec/bnf.md と spec/spec.md の文法ブロックを Spec/Bnf.lean の値から、spec/contract-bnf.md の文法ブロックを Spec/ContractBnf.lean の値から書き出す（lake build bnfdoc が先）。--check で最新か確かめる
ruby check_bnf.rb '{[]}-% a' 4  # 文法の値を、Lean ワーカーの構文判定と全列挙で照合する（--frag N、--jsonl FILE も使える）
ruby mutation.rb --jobs 4   # 実装を 1 か所ずつ書き換えた変異ワーカーを、共有テストと spec.md の例で検出する（約 15〜30 分。--check は一覧の検査だけ）
ruby check_contract_bnf.rb 3000 1  # Contract の文法の値（Spec/ContractBnf.lean）を、文法から導出した文と、それを壊した文で、Lean ワーカーと照合する
ruby gen_contract_rules.rb  # Contract の規則 ID（spec/contract.md の印）と Spec/、共有テストの対応を検査し、spec/contract-formal.md の表を書き出す。--check で最新か確かめる
ruby mutation_contract.rb --jobs 4  # Contract の実装を 1 か所ずつ書き換えた変異ワーカーを、共有テスト（tests/contract）で検出する（約 2 分。--check は一覧の検査だけ）
ruby check_spec.rb          # Natsuzora/Spec/ が閉じている（定義だけ、import は Spec だけ）ことを検査する（check.sh が実行する）
SCALE=smoke ./nightly.sh all # 夜間の照合の縮小版（動作確認用）。本番は .github/workflows/nightly.yml
lake build worker enum      # Lean ワーカーと全列挙の生成器（check.sh の最後にも含まれる）
cd ../rust
NATSUZORA_DIFFTEST_LEAN_CMD=formal/.lake/build/bin/worker cargo test -p natsuzora-difftest
```

### Tree-sitter

```bash
cd tree-sitter
npm install          # 依存関係インストール
npx tree-sitter generate  # パーサー生成
npx tree-sitter parse <file.tmpl>  # パース確認
ruby check_shared.rb       # tests/*.json の全テンプレートを解析し、仕様の判定と比べる（generate のあとに実行する）
```

## アーキテクチャ

全実装が同じパイプライン構造を持つ：

```
render(source, data)
    ↓
Lexer → Token[] → Parser → AST::Template → Renderer → String
                              ↑
          TemplateLoader（Rust は Partials）(include時)
```

### 主要コンポーネント

| コンポーネント | 責務 |
|---------------|------|
| Lexer | 字句解析（TEXT ↔ タグ切替、コメント、空白制御） |
| Parser | 再帰下降構文解析、予約語検証 |
| AST | ノード定義（Template, Text, Variable, IfBlock, etc.） |
| Context | スコープスタック管理、名前解決、シャドーイング検出 |
| Renderer | AST評価、HTMLエスケープ適用 |
| TemplateLoader | パーシャル読込、循環検出、パストラバーサル防止。Rust では `Partials` が読込とパストラバーサル防止を担い、パースしたパーシャルをテンプレート間で共有して保持する。循環検出は Renderer が行う |

## 言語仕様の要点

詳細は `spec/spec.md` を参照。

### Truthiness（偽とみなす値）

`false`, `null`, `0`, `""`, `[]`, `{}`

### 文字列化

- 可: String, Integer, null
- エラー: Boolean, Array, Object

### 予約語

`if`, `unless`, `else`, `each`, `as`, `in`, `of`, `unsecure`, `true`, `false`, `null`, `include`

### 禁止プレフィックス

- `_` で始まる識別子
- `@` を含む識別子

### 制約

- シャドーイング禁止（include引数を除く）
- 未定義変数は即時エラー
- `each` は配列のみ、配列以外はエラー
- include循環検出でエラー
- パストラバーサル禁止

## 共有テストケース

`tests/` ディレクトリに全実装で使用するテストケースがある。新機能追加時は必ずここにテストを追加し、全実装でパスすることを確認する。

## 実装変更時の注意

規範は、規則の範囲で分ける。`spec.md`、`bnf.md` に `<!-- rule: ID -->` の印がある規則は、`formal/Natsuzora/Spec/` の Lean の定義が規範で、`spec.md` は、同じ規則を人が読む正本である。対象外（§4.6.1、§4.6.4、リソースの上限）と、設計意図、例、注は `spec.md` が規範である。詳細は `spec/formal.md` の「位置づけ」。

1. `spec/spec.md`（か `bnf.md`）の文と、`formal/Natsuzora/Spec/` の規則を、同じ PR で変える。規則を足すなら ID を足し、`spec.md` に `<!-- rule: ID -->` を付ける
2. `tests/` に対応するテストケースを追加
3. 生成物を更新（`formal/` で `gen_golden.rb`、`gen_spec_examples.rb`、`gen_bnf.rb`、`gen_e5.rb`）し、`check.sh` を通す。規則を足したときは `formal/mutants.rb` に変異を足す
4. 全実装（Rust, Ruby）を更新し、テストがパスすることを確認。実装と Lean がずれたときは、実装を直す
