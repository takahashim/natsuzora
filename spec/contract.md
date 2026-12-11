# Natsuzora Contract 仕様書

バージョン: 2.0

## 概要

Natsuzora Contract (旧称: Subaru）は、データ構造を記述するためのスキーマ言語である。JSONデータのバリデーション、コード生成、ドキュメント生成などに使用できる。TypeScript、Go、GraphQL などに影響を受けた独自記法を採用している。

本仕様書のリファレンス実装は Natsuzora エコシステムが提供する:

- Ruby: `Natsuzora::Contract` モジュール (`natsuzora` gem に同梱)
- Rust: `natsuzora-contract` crate (natsuzora workspace のメンバー)
- 共有テスト: `natsuzora/tests/contract/*.json` (Ruby/Rust 双方が消費)

`.ntzr` テンプレート (Natsuzora 言語) と `.ntzc` ファイル (Natsuzora Contract 記法) は対で使うことが想定されている。Natsuzora Contract 言語自体は Natsuzora 非依存だが、本仕様書ではエコシステム内での既定 (`.ntzc` 拡張子、API 名) を併記する。

## 設計方針

1. シンプル: 最小限のキーワードと構文
2. 可読性: 人間が読み書きしやすい記法
3. JSONとの親和性: JSONのサブセットを対象とし、相互変換が容易

## データモデル

Natsuzora Contract が記述するデータ構造は JSON のサブセットである。

### 許可される型

| JSON型 | Natsuzora Contract での扱い |
|--------|-----------------|
| string | 文字列（UTF-8） |
| number（整数） | 符号付き整数（`-(2^53-1)` から `2^53-1`） |
| boolean | 真偽値（`true` / `false`） |
| null | null |
| array | 配列 |
| object | オブジェクト |

### 禁止される値

| 値 | 理由 |
|----|------|
| 浮動小数点数 | テンプレートでの表示形式が不定になるため禁止。表示前に整数または文字列に変換すること |
| NaN, Infinity | JSON標準外であり、禁止 |

### フィールド名の制約

JSONオブジェクトのキー（フィールド名）は、Natsuzora Contractの識別子規則に従う必要がある:

- 先頭は小文字（`a-z`）
- 2文字目以降は英数字またはアンダースコア（`A-Z`, `a-z`, `0-9`, `_`）

以下のフィールド名は使用できない:

```json
{
  "user-name": "...",      // NG: ハイフン禁止
  "123abc": "...",         // NG: 数字始まり禁止
  "User": "...",           // NG: 大文字始まり禁止（型名と区別できない）
  "@special": "..."        // NG: 特殊文字禁止
}
```

### 設計意図

Natsuzora Contract は Natsuzora テンプレートのためのデータ構造を記述する目的で設計された。
Natsuzoraテンプレートは表示専用であり、計算やデータ加工は行わない。浮動小数点数の表示形式（小数点以下の桁数、丸め方、ロケール依存の区切り文字など）はアプリケーション側で決定するべきであり、スキーマ層で扱うべきではない。そのため、Natsuzora Contract では整数と文字列のみを数値型として扱い、浮動小数点数を禁止する。数値の表示が必要な場合は、事前に文字列へ変換することを想定している。

## 字句構造

### 文字エンコーディング
<!-- rule: lex.encoding -->

スキーマは UTF-8 のテキストである。バイト列として受け取る実装は、字句解析より先に、全体が有効な UTF-8（RFC 3629）であるかを 1 回だけ検査する。
過長表現、サロゲート、`U+10FFFF` を超える値、途中で終わる列、先頭にできないバイトを含むものは無効で、パースエラーとする。
有効であれば、先頭の `U+FEFF`（BOM）も、ほかの文字と同じ 1 文字として扱う（予期しない文字になるので、パースエラーである）。
検査は、文字列の宣言上のエンコーディングによらず、バイト列を UTF-8 として読んで行う。

### 空白と改行
<!-- rule: lex.whitespace -->

- スペース（` `）とタブ（`\t`）はトークン区切りとして機能し、無視される
- 改行（`\n` または `\r\n`）はフィールド区切りとして機能する
- 連続した改行（空行）は無視される

### 識別子
<!-- rule: lex.identifier -->

#### フィールド名（field name）
- 先頭は小文字（`a-z`）
- 2文字目以降は英数字またはアンダースコア（`A-Z`, `a-z`, `0-9`, `_`）
- 例: `name`, `userId`, `created_at`

#### 型名（type name）
- 先頭は大文字（`A-Z`）
- 2文字目以降は英数字またはアンダースコア（`A-Z`, `a-z`, `0-9`, `_`）
- 例: `User`, `Comment`, `BlogPost`

### キーワードとコンテキスト

Natsuzora Contractには予約語がない。`type`, `string`, `integer`, `bool`, `scalar` はすべてフィールド名としても使用できる。

これらの識別子は文脈(登場する位置)によって解釈が決まる。

| 識別子 | 型位置（`:` の後） | フィールド位置（`:` の前） |
|--------|-------------------|--------------------------|
| `type` | エラー | フィールド名として有効 |
| `string` | 組み込み型 | フィールド名として有効 |
| `integer` | 組み込み型 | フィールド名として有効 |
| `bool` | 組み込み型 | フィールド名として有効 |
| `scalar` | 組み込み型 | フィールド名として有効 |

```
# すべて有効
type: string          # フィールド名 "type"、型 string
string: string        # フィールド名 "string"、型 string
integer: integer      # フィールド名 "integer"、型 integer
```

`type` キーワードは「`type` + 大文字始まりの型名」というパターンでのみ型定義として認識される。

```
type User { }         # 型定義（type + User）
type: string          # フィールド（type + :）
type {                # フィールド（type + {）
  name: string
}
```

### コメント
<!-- rule: lex.comment -->

`#` から行末までがコメントとなる。コメントはパース時に無視される。

```
# これはコメント
name: string  # 行末コメントも可能
```

## 基本型
<!-- rule: type.builtin -->

| 型名 | 説明 |
|------|------|
| `string` | 文字列のみ |
| `integer` | 整数のみ |
| `bool` | 真偽値のみ |
| `scalar` | `string \| integer`（文字列化可能な値、`bool`は含まない） |

### 型の使い分け

- 文字列化が必要な値 → `scalar`（string または integer）
- 条件判定に使用する値 → `bool`
- 明確に文字列のみの場合 → `string`
- 明確に整数のみの場合 → `integer`

## 修飾子

修飾子は基本型の後ろに付与し、null および空文字列の扱いを指定する。
オブジェクト、配列には付与できない。

| 修飾子 | 意味 | バリデーション |
|--------|------|---------------|
| （なし） | null不可、空文字列OK | `null` → エラー、`""` → OK |
| `?` | null許容 | `null` → OK、`""` → OK |
| `!` | null不可、空文字列も不可 | `null` → エラー、`""` → エラー |

### 例

```
name: string      # null不可、空文字列OK
name: string?     # null許容
name: string!     # null不可、空文字列も不可
count: integer    # null不可
count: integer?   # null許容
isActive: bool    # 真偽値
value: scalar     # string | integer、null不可
value: scalar?    # string | integer | null
value: scalar!    # string | integer、null不可、空不可
```

## 型定義
<!-- rule: typedef -->

`type` キーワードを使って名前付き型を定義できる。

### 構文

```
type 型名 {
  フィールド定義...
}
```

### 規則

- 型名は大文字始まり（PascalCase）
- 型定義はファイル先頭（ルート定義より前）に配置する。ルート定義のあとに型定義を書くとパースエラーとする
- 同じ名前の型定義を 2 つ書くことはできない（パースエラー）
- 循環参照は許容される（「型の解決」）

### 例

```
type Comment {
  user {
    name: string
  }
  body: string!
}

type Profile {
  name: string
  bio: string?
}

type Author {
  profile: Profile
}
```

## 検証

スキーマ（契約）とデータ（JSON）を与えると、データが契約に合うか（有効か）を判定する。データはルートがオブジェクトである。

### 規則

- **オブジェクト**：データはオブジェクトでなければならない。定義したフィールドは、すべて必須で、キーが存在しなければならない。キーが存在すれば、値を、そのフィールドの型で検証する。定義にないキーは無視する。 <!-- rule: validate.object -->
- **配列**：データは配列でなければならない。要素を 1 つずつ、要素の型で検証する。 <!-- rule: validate.array -->
- **文字列**：JSON の文字列。`!` 修飾子のときは空文字列を許さない。 <!-- rule: validate.scalar -->
- **整数**：JSON の整数で、`-(2^53-1)` から `2^53-1` の範囲。浮動小数点数は、`3.0` のように整数とみなせる値も含めて、整数ではない。
- **真偽値**：`true` か `false`。
- **`scalar`**：文字列か整数（上の規則に合うもの）。真偽値は含まない。
- **null**：`?` 修飾子の型だけが許す。それ以外の型（オブジェクトと配列を含む）は、null を許さない。 <!-- rule: validate.null -->
- **型参照**：型定義の内容で検証する。

データを辿りながら、最初に見つけた誤りで、検証を終える。複数の誤りがあるとき、どれを報告するかは、仕様に決めない（実装によってよい）。

### 誤りの位置
<!-- rule: validate.error-position -->

誤りは、位置（パス）を持つ。パスは、ルートを `$` として、オブジェクトのキーを `.キー`、配列の添字を `[添字]` で連ねる（例：`$.user.tags[2]`）。
必須フィールドが存在しない誤りの位置は、そのフィールドのキーまでを含む（`$.user.name`）。
データを辿る前に分かる誤り（「型の解決」の、使えない型の参照）の位置は、`$` とする。

## 型の解決

型参照は、スキーマ全体の型定義に対して解決する。型定義の順序には依存しない。

- 未定義の型を参照するスキーマは、パースエラーとする。 <!-- rule: doc.refs-defined -->
- 型定義は、循環してよい（互いを参照してよい）。型参照は、検証でデータを辿るときに、必要になった時点で解決する。データは有限なので、検証は必ず終わる。 <!-- rule: type.reference -->
- 2 世代記法（後述）で、検証する世代の契約から、その世代では使えない型（`current` での `+ type`、`next` での `- type`）を参照するときは、データによらず、検証の誤り（位置は `$`）とする。 <!-- rule: target.refs-available -->

## オブジェクト

オブジェクトは `{` `}` で囲んで定義する。

```
user {
  name: string!
  email: string?
  age: integer
}
```

ネストも可能である。

```
article {
  title: string!
  author {
    name: string!
    bio: string?
  }
}
```

定義された型も使用できる。

```
article {
  author: Author
  featured: bool
  comments: []Comment
}
```

## 配列
<!-- rule: type.array -->

配列は `[]` を型の前に付与する。

### スカラー配列

```
tags: []string        # 文字列の配列
numbers: []integer    # 整数の配列
flags: []bool         # 真偽値の配列
values: []scalar      # string | integer の配列
```

### 型参照配列

```
comments: []Comment   # Comment型の配列
```

### インラインオブジェクト配列

```
items: []{
  title: string!
  count: integer
}
```

## フィールド名の重複
<!-- rule: doc.unique-names -->

同じオブジェクト（ルートを含む）に、同じ名前のフィールドを 2 つ書くことはできない（パースエラー）。差分マーカーが違っても同じである。

## フィールド区切り
<!-- rule: layout.line -->

フィールドは、1 行に 1 つずつ書く。型定義も同じである。

- フィールド（差分マーカーがあれば、マーカー）は、行の先頭から始める。同じ行の前に、別のフィールドや `{` があってはならない。
- ブロックを閉じる `}` は、行の先頭に書く。同じ行の前に、フィールドがあってはならない。
- 中身のないブロックは、`{}` か `{ }` と書いてよい。
- 行末にはコメントを書いてよい。空行とコメントだけの行は、どこにあってもよい。

この規則に反するスキーマは、パースエラーとする。

```
type User {
  name: string
  age: integer
}

user {
  name: string!   # 行末のコメント
  tags: []string
}
empty {}
```

```
a: string b: string     # エラー（1 行に 2 つのフィールド）
user { name: string }   # エラー（`{` と同じ行にフィールドがある）
user {
  name: string }        # エラー（`}` がフィールドと同じ行にある）
```

カンマは使わない。

## コメント

`#` から行末までがコメントとなる。

```
# ページテンプレート用コントラクト
title: string!       # ページタイトル（必須）
description: string? # 説明（省略可）
```

## 正しいNatsuzora Contractの例

```
# 型定義
type Comment {
  user {
    name: string
    avatar: string?
  }
  body: string!
  createdAt: string
}

type Profile {
  name: string!
  bio: string?
  avatar: string?
}

type Author {
  profile: Profile
  isAdmin: bool
}

# ルート定義
title: string!
description: string?

article {
  author: Author
  featured: bool
  comments: []Comment
  tags: []string
}
```

## ファイル構成

```
[型定義セクション]
type TypeA { ... }
type TypeB { ... }

[ルート定義セクション]
field1: type
field2 { ... }
```

型定義はルート定義より前に配置する。

## 2世代記法（Migration Markers）

コントラクトファイルに「現行」と「次期」の2世代分の情報を持たせることで、テンプレートとJSONバックエンドの段階的な移行を支援する。

### 差分マーカー
<!-- rule: marker.fold -->

マーカーは、ルートのフィールド、型定義全体（`+ type`、`- type`）、型定義の中のフィールド、ブロック（オブジェクトと配列のインラインオブジェクト）の中のフィールドに付けられる。
マーカーは、パース時に、2 つの世代（現行と次期）に畳み込む。世代ごとに、`+` のフィールドは次期だけに、`-` のフィールドは現行だけに、`*` のフィールドは、`->` の左の型を現行に、右の型を次期に置く。
ブロックの中でも同じで、ブロックと型定義の本体は、世代ごとの本体になる。型定義にマーカーがなくても、本体の中のマーカーのために、世代で本体が違うことがある。
検証は、検証する世代の契約に対して行う（「検証」）。

| マーカー | 意味 | 構文 |
|----------|------|------|
| `+` | 次期で追加 | `+ field: type` |
| `-` | 次期で削除 | `- field: type` |
| `*` | 次期で変更 | `* field: old_type -> new_type` |

### 使用例

```
# 型定義にもマーカー適用可能
+ type NewType {
    name: string
}

- type DeprecatedType {
    old: string
}

type User {
  name: string
  + email: string        # 次期で追加
  - legacyId: integer    # 次期で削除
  * age: integer -> scalar   # 型変更
  * bio: string -> string?   # 修飾子変更
}

# ルート定義
title: string!
+ subtitle: string?
- oldField: scalar

items: []{
  name: string
  + price: integer    # 配列内オブジェクトでも使用可能
}
```

### バリデーションモード
<!-- rule: target.table -->

差分マーカー付きコントラクトは、現行世代または次期世代のいずれかでバリデーションできる。

| マーカー | current（現行） | next（次期） |
|----------|-----------------|--------------|
| `+ field` | 無視（存在しない） | 必須 |
| `- field` | 必須 | 無視（存在しない） |
| `* field: A -> B` | 型A | 型B |
| （マーカーなし） | そのまま | そのまま |

### 制約

#### 1. 2世代のみ記述可能

差分マーカーのネストは禁止する。
   ```
   + + field: string   # エラー: 2重マーカー
   ```

#### 2. 変更マーカーの構文として `*` の後ろには必ず `->` を含む
<!-- rule: marker.changed -->

```
* field: integer -> scalar   # OK
* field: integer             # エラー: -> がない
```

#### 3. 型定義の変更マーカーでは `type` 自体には `*` は使えない

```
+ type NewType { ... }       # OK: 型追加
- type OldType { ... }       # OK: 型削除
* type ChangedType { ... }   # エラー: 型の変更は内部フィールドで表現
```

詳細な文法制約は `contract-bnf.md` の「差分マーカーの制約」セクションを参照。

### ワークフロー

1. **差分検出**: テンプレートから抽出したコントラクトと既存コントラクトを比較し、差分マーカーを自動付与
2. **移行期間**: `current` と `next` の両方でバリデーション可能
3. **確定**: 移行完了後、差分マーカーを消して次期を現行に適用

## CLI の差分マーカーの扱い

パーサーは、型定義とブロックの中のマーカーを、2 つの世代に畳み込む（「差分マーカー」）。`natsuzora-contract` CLI の `apply`（現行と次期の適用）は、畳み込んだ結果を使うので、これらのマーカーを正しく扱う。
一方、`write` と `sync` は、畳み込んだ結果を書くので、型定義とブロックの中のマーカーを、そのままの形では保存しない（ルートのフィールドと型定義全体のマーカーは保存する）。

## CLI のファイル安全性

`natsuzora-contract` CLI は、テンプレートおよびコントラクトをプロジェクト内の通常ファイルとして扱う。
意図しないプロジェクト外ファイルの読み書きを避けるため、以下を安全上の制約とする。

- include の解決結果が `include_root` 外を指す場合はエラーとする。シンボリックリンクによる `include_root` 外への参照もエラーとする。
- テンプレートおよびコントラクトのディレクトリ走査では、シンボリックリンクのディレクトリを辿らない。
- `sync` / `apply` が `.ntzc` を書き込むとき、対象ファイルまたは親ディレクトリの経路にシンボリックリンクが含まれる場合はエラーとする。
- これらの制約は、信頼できないリポジトリや作業ツリーに対して CLI を実行した場合のファイル漏えい・意図しない上書きを防ぐためのものである。

## BNF

詳細な文法定義は `contract-bnf.md` を参照。
