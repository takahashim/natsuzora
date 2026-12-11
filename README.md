# Natsuzora

Natsuzora（なつぞら）は、表示専用のミニマルなテンプレート言語です。静的HTML生成やアプリ内テンプレートでの利用を想定しています。

## 特徴

- ロジック最小限で決定的評価（同じ入力なら常に同じ出力）
- デフォルトでHTMLエスケープ（`{[!unsecure ... ]}` のみ非エスケープ）
- 副作用・外部参照なし（DB/HTTP/乱数/現在時刻などを使わない）
- Rust実装とRuby実装を提供

## 現行仕様

- 言語仕様: v4.2
- ファイル拡張子: `.ntzr`
- デリミタ: `{[` ... `]}`

## 主要構文

```ntzr
{[ user.name ]}              <!-- 変数展開（HTMLエスケープあり） -->
{[ user.name? ]}             <!-- nullable modifier -->
{[ user.name! ]}             <!-- required modifier -->

{[#if user.active]}...{[#else]}...{[/if]}
{[#unless has_error]}...{[/unless]}
{[#each items as item]}...{[/each]}

{[!unsecure trusted_html ]}  <!-- 非エスケープ出力 -->
{[!include /components/card title=item.title ]}
{[% this is a comment ]}     <!-- コメント -->

{[{]}                        <!-- リテラル "{[" -->
```

### 空白制御

```ntzr
{[-#each items as item-]}
<li>{[ item ]}</li>
{[-/each-]}
```

## ディレクトリ構成

```text
natsuzora/
├── spec/                         # 言語仕様（spec.md, bnf.md）
├── tests/                        # 共有仕様テスト（JSON）
├── rust/
│   ├── Cargo.toml                # workspace
│   └── crates/
│       ├── natsuzora/            # Rust公開API
│       ├── natsuzora-ast/        # AST/parse層
├── ruby/                         # Ruby gem
└── tree-sitter/                  # tree-sitter grammar
```

## Rust実装

```rust
use serde_json::json;

let html = natsuzora::render(
    "Hello, {[ name ]}!",
    &json!({"name": "World"}),
).unwrap();
assert_eq!(html, "Hello, World!");
```

`{[!unsecure ...]}`は安全かつ壊れていないHTMLフラグメントのみに対して使用してください:

```rust
let html = natsuzora::render(
    "{[!unsecure trusted_html ]}",
    &json!({"trusted_html": "<strong>OK</strong>"}),
).unwrap();
```

### includeあり

テンプレートは 1 回パースして、何度も描画します。
パーシャルは `Partials` が、初めて include されたときに読んでパースし、保持します。
同じ `Partials` を複数のテンプレートで共有できます。

```rust
use natsuzora::{Partials, Template};
use serde_json::json;

let partials = Partials::new("templates/shared")?;
let page = Template::parse("{[!include /components/header ]}")?.with_partials(&partials);
let html = page.render(&json!({}))?;
```

保持したパーシャルは、ファイルが変わっても読み直しません。変更を反映するには `Partials` を作り直します。

`include_root` 外を指す include はエラーになります。`natsuzora-contract`
CLI でも、プロジェクト外の読み書きを防ぐため symlink ディレクトリの走査や
symlink 経由の `.ntzc` 書き込みを拒否します。

## Ruby実装

```ruby
result = Natsuzora.render(
  "Hello, {[ name ]}!",
  { "name" => "World" }
)
```

`{[!unsecure ...]}`は安全かつ壊れていないHTMLフラグメントのみに対して使用してください:

```ruby
result = Natsuzora.render(
  "{[!unsecure trusted_html ]}",
  { "trusted_html" => "<strong>OK</strong>" }
)
```

## 仕様

詳細は [spec.md](spec/spec.md) を参照してください。

## ライセンス

MIT
