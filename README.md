# Natsuzora

Natsuzora（なつぞら）は、表示専用のミニマルなテンプレート言語です。静的HTML生成やアプリ内テンプレートでの利用を想定しています。

## 特徴

- ロジック最小限で決定的評価（同じ入力なら常に同じ出力）
- デフォルトでHTMLエスケープ（`{[!unsecure ... ]}` のみ非エスケープ）
- 変数展開を書いた位置をHTMLとして検査し、エスケープでは守れない位置（`onclick`、`javascript:` のURLなど）への出力をエラーにする
- 副作用・外部参照なし（DB/HTTP/乱数/現在時刻などを使わない）
- Rust実装とRuby実装を提供

## 現行仕様

- 言語仕様: v4.3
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

## 出力の文脈の検査

信頼できないデータによるスクリプトの自由な実行を防ぐため、描画の前にテンプレートのテキストをHTMLとして読み、データでスクリプトが実行できる位置に書いた変数展開をエラーにします。

```ntzr
<a href="/items/{[ id ]}">{[ title ]}</a>  <!-- 書ける -->
<a href="{[ url ]}">                       <!-- 書ける。値が javascript: などで始まれば文脈エラー -->
<div style="width: {[ pct ]}%">            <!-- 書ける。値に使える文字は限られる -->
<button data-id="{[ id ]}">                <!-- 書ける。スクリプトに渡すデータは data- 属性に入れる -->

<a onclick="{[ code ]}">                   <!-- コンテキストエラー -->
<input value={[ v ]}>                      <!-- コンテキストエラー（引用符で囲まない属性値） -->
<script>var v = "{[ v ]}";</script>        <!-- コンテキストエラー -->
```

エラーの検出は2種類あります。

- **テンプレートだけで決まるエラー** タグの中で引用符の外、`on...` の属性、`srcdoc`、`script` の `src`、`base` の `href`、`script` と `style` の中身、HTMLのコメントの中に書いた変数展開は、データによらずエラーになります。評価されない分岐の中でも検出します。
- **描画の時に値を見るエラー** URLの属性（`href`、`src`、`action` など）の先頭に置いた値は、相対URLか、`http`、`https`、`mailto`、`tel` のスキームでなければなりません。`style` 属性に入れる値は、ASCIIの英数字、空白、`#`、`%`、`.`、`,`、`-`、`_` だけでできていなければなりません。

`Policy` でルールを追加できます。変数展開を許さない属性の追加（クライアント側のフレームワークが評価する `x-on:` など）、名前がスクリプトの属性と重なる `data-` 属性（`data-to` など）を明示的に禁止します。

```rust
let policy = natsuzora::Policy::default().forbid_prefix("x-on:");
let page = natsuzora::Template::parse_with_policy(source, &policy)?;
```

```ruby
policy = Natsuzora::Policy.new(forbidden_prefixes: ['x-on:'])
Natsuzora.render(source, data, policy: policy)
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
