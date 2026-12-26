# ミニマルテンプレート言語 Natsuzora 仕様書 v4.3

## 0. メタ情報

- Version: 4.3
- Status: 確定
- 対象実装: Rust / Ruby （共通仕様）
- ファイル拡張子: `.ntzr`
- 規範の範囲: 規則 ID の印（`rule:` で始まる HTML コメント）がある規則は、`formal/Natsuzora/Spec/` の Lean の定義が規範であり、この文書は同じ規則を人が読む正本である。対象外（4.6.1、4.6.4、リソースの上限）、設計意図、例、注は、この文書が規範である（`spec/formal.md`）。

## 1. 概要と設計理念

Natsuzoraは、HTML生成に特化したミニマルなテンプレート言語である。

### 1.1 設計理念

- ロジックは最小限で予測可能: 関数呼び出しや演算子は禁止する。条件分岐は値の有無や型に基づく真偽判定のみに制限する。
- 決定的な評価: 同一のテンプレートと同一の入力データ（と同一の、属性の指定、4.7.7）からは、常に同一の出力が得られる。現在時刻、乱数、外部IOなどの非決定的な要素は一切排除する。
- デフォルトで安全: 明示的な指定がある場合を除き、すべての変数値はHTMLエスケープされる。属性値や要素の中身がスクリプトとして解釈される位置には、変数値を書けない（4.7）。守るのは、データによるスクリプトの実行で、テンプレートの作成者は信頼する（4.7 の「想定する脅威」）。また特定のディレクトリの外のファイルにアクセスすることは記法上許されない(書けない)。
- 副作用の排除: 与えれたJSONオブジェクトの参照のみを行い、状態の変更や外部への副作用を持たない。DB参照、HTTPリクエスト、環境変数アクセスなども行わない。

### 1.2 実行モデル

1. ルートとなるJSONオブジェクトを1つ入力として受け取る。
2. テンプレートを上から順に評価する。この際、`include`構文は指定された別テンプレートの内容をその場で評価・挿入するトリガーとなり、最終的に各ノードがテキストに変換される。
3. 変数評価で得た値は、後述の規則に従い文字列化し、(`{[!unsecure .... ]}`内を例外として)必ずHTMLエスケープ後に出力する。変数展開を書ける位置は、評価の前に、テンプレートのテキストから決める（出力の文脈、4.7）。
4. 評価中にエラーが発生した場合は、即座にレンダリングを中断し、部分的な結果を返さない。 <!-- rule: error.node-order -->

## 2. 字句構造 (Lexical Structure)

ソースコードはUTF-8エンコーディングされた文字列として扱う。 <!-- scope: intro -->

### 2.0 文字エンコーディングの検査

テンプレート（`include` で読み込むパーシャルを含む）は、バイト列として受け取り、字句解析より先に、全体が有効なUTF-8（RFC 3629）であるかを1回だけ検査する。 <!-- rule: utf8.check-first --> <!-- rule: include.invalid-utf8-partial -->
次のいずれかを含むバイト列は、無効であり、構文エラー（6章）とする。 <!-- rule: utf8.invalid -->

- 先頭バイトとして許されないバイト（`0x80`〜`0xC1`、`0xF5`〜`0xFF`）、または、先頭バイトに続かない続きバイト（`0x80`〜`0xBF`）。
- 過長表現（例: `U+0000`〜`U+007F` を2バイト以上で書いたもの）。
- サロゲート（`U+D800`〜`U+DFFF`）の符号化、または `U+10FFFF` を超える値の符号化。
- 途中で終わる列（必要な続きバイトが足りない）。

有効であれば、先頭の `U+FEFF`（BOM）も、ほかの文字と同じ1文字として扱う（取り除かない）。 <!-- rule: utf8.bom -->
検査を通ったあとの処理は、文字（Unicode のスカラー値）の列に対して行う。
入力データの文字列（オブジェクトのキーを含む）が、ホスト言語の都合で無効なUTF-8を持つ場合は、3.2 の禁止される値として、型エラーとする（Ruby 実装は `Payload` で検査する。JSON として読み込む実装では、JSON の構文エラーとして先に拒否される）。検査は、文字列の宣言上のエンコーディングによらず、バイト列をUTF-8として読んで行う。

### 2.1 字句定義

- 空白(Whitespace): スペース (`U+0020`)、タブ (`U+0009`)、改行 (LF `U+000A`, CR `U+000D`)。
- 識別子(Identifier): `[A-Za-z][A-Za-z0-9_]*` にマッチする文字列のうち、予約語以外のもの。`_`で始まる識別子は予約されており使用できない。 <!-- rule: syntax.ident -->
- パス(Path): `Identifier` をドット `.` で連結したもの（例: `author.name`）。 <!-- rule: syntax.path -->
- インクルード名セグメント(Name Segment): `[A-Za-z][A-Za-z0-9_]*` にマッチする文字列。`Identifier` と違い、予約語でもよい。
- インクルード名(Include Name): `/`で始まり、名前セグメントをスラッシュ`/`で連結した論理名（例: `/components/card`、`/layout/each`）。
- タグ(Tag): `{[` で始まり `]}` で終わる構文要素。

### 2.2 予約語

以下の単語は識別子として使用できない。字句解析または構文解析の段階でエラーとする。 <!-- rule: syntax.reserved -->

`if`, `unless`, `else`, `each`, `as`, `in`, `of`, `unsecure`, `true`, `false`, `null`, `include` <!-- scope: cont -->

例外として、インクルード名のセグメントには予約語を使える（4.5.5）。`_`で始まる名前は、インクルード名のセグメントでも使えない。 <!-- scope: cont -->

### 2.3 デリミタとエスケープ

- 開始デリミタ: `{[`
- 終了デリミタ: `]}` <!-- rule: lex.tag-end -->
- デリミタエスケープ: `{[{]}` <!-- rule: lex.delimiter-escape -->
  - これは単一のトークンとして扱われ、テキストノード `{[` として出力される。 <!-- rule: utf8.literal-any-text -->
  - 制約: 文字列 `"{[{]}"` と完全に一致する必要があり、内部に空白を含めてはならない。また、空白制御 `{[-` `-]}` との併用はできない。

## 3. データモデル

### 3.1 型システム

テンプレートエンジン内部で扱える値の型は以下に限定される。 <!-- rule: data.types -->

|      型     | 説明・制約                                                                     |
|-------------|--------------------------------------------------------------------------------|
| Integer     | 符号付き整数。`-(2^53-1)`から`2^53-1`の範囲（`Number.MAX_SAFE_INTEGER`準拠）。 |
| String      | UTF-8 文字列。                                                                 |
| Boolean     | `true` または `false`。                                                        |
| Null        | 値が存在しないことを示す `null`。                                              |
| Array       | 上記の型を要素に持つ順序付きリスト。                                           |
| Map(Object) | 文字列をキーとし、上記の型を値に持つ連想配列。                                 |

### 3.2 禁止される値

入力データに以下の型が含まれていた場合、実行時エラーとして処理を中断する。 <!-- scope: intro -->

- 浮動小数点数 (ただし、`3.0`のように整数とみなせる値はIntegerとして扱う) <!-- rule: data.whole-float -->
- 範囲外の整数（3.1 の範囲を超える値。`3.0`のように整数とみなせる浮動小数点数も、Integerとして扱った値が範囲外ならこれに当たる）
- 無効なUTF-8を含む文字列（2.0）
- 日付・時刻型
- 関数、クロージャ、その他オブジェクト

この検査は入力データの全体に対して行い、テンプレートが参照しない値も対象にする。 <!-- rule: data.root-valid -->
ルートが連想配列（Map）でない場合も同じく実行時エラーとする。
このエラーは型エラー（6 章）に分類する。

##### 設計意図

浮動小数点を許すのは、JavaScriptでは`3`と`3.0`の区別をつけないため。

### 3.3 真偽判定 (Truthiness)

`if`, `unless` での評価において、以下の値は **偽 (Falsy)** とみなす。 <!-- rule: truthy.table -->

- Boolean: `false`
- Null: `null`
- Integer: `0`
- String: 空文字列 `""`
- Array: 要素数0の配列 `[]`
- Map: エントリ数0のオブジェクト `{}`

これら以外の全ての値は **真 (Truthy)** とみなす（例: 文字列の `"0"`）。 <!-- scope: cont -->

上の表を、機械が読める例にしたもの（`formal/gen_spec_examples.rb` が Lean の定理にする。書式は `tests/README.md` の共有テストと同じ）。

```ntzr-example
{"name":"§3.3 truthiness of false","template":"{[#if v]}T{[#else]}F{[/if]}","data":{"v":false},"expected":"F"}
{"name":"§3.3 truthiness of null","template":"{[#if v]}T{[#else]}F{[/if]}","data":{"v":null},"expected":"F"}
{"name":"§3.3 truthiness of 0","template":"{[#if v]}T{[#else]}F{[/if]}","data":{"v":0},"expected":"F"}
{"name":"§3.3 truthiness of \"\"","template":"{[#if v]}T{[#else]}F{[/if]}","data":{"v":""},"expected":"F"}
{"name":"§3.3 truthiness of []","template":"{[#if v]}T{[#else]}F{[/if]}","data":{"v":[]},"expected":"F"}
{"name":"§3.3 truthiness of {}","template":"{[#if v]}T{[#else]}F{[/if]}","data":{"v":{}},"expected":"F"}
{"name":"§3.3 truthiness of \"0\"","template":"{[#if v]}T{[#else]}F{[/if]}","data":{"v":"0"},"expected":"T"}
{"name":"§3.3 truthiness of true","template":"{[#if v]}T{[#else]}F{[/if]}","data":{"v":true},"expected":"T"}
{"name":"§3.3 truthiness of 1","template":"{[#if v]}T{[#else]}F{[/if]}","data":{"v":1},"expected":"T"}
{"name":"§3.3 truthiness of \"a\"","template":"{[#if v]}T{[#else]}F{[/if]}","data":{"v":"a"},"expected":"T"}
{"name":"§3.3 truthiness of [1]","template":"{[#if v]}T{[#else]}F{[/if]}","data":{"v":[1]},"expected":"T"}
{"name":"§3.3 truthiness of {\"a\":1}","template":"{[#if v]}T{[#else]}F{[/if]}","data":{"v":{"a":1}},"expected":"T"}
```

### 3.4 文字列化 (Stringification)

変数展開時の文字列変換ルールは以下の通りである。 <!-- scope: intro -->

| 入力値       | 文字列化結果                               |
|--------------|--------------------------------------------|
| String       | そのまま（後述のHTMLエスケープ適用）       |
| Integer      | 10進数表記（例: `123`, `-45`）             | <!-- rule: stringify.integer -->
| Null         | 不可（エラー）※ `?`修飾子で変更可      |
| Boolean      | 不可（エラー）                         | <!-- rule: stringify.unprintable -->
| Array / Map  | 不可（エラー）                         |

上の表を、機械が読める例にしたもの（`formal/gen_spec_examples.rb` が Lean の定理にする。書式は `tests/README.md` の共有テストと同じ）。

```ntzr-example
{"name":"§3.4 stringify \"abc\"","template":"{[ v ]}","data":{"v":"abc"},"expected":"abc"}
{"name":"§3.4 stringify 123","template":"{[ v ]}","data":{"v":123},"expected":"123"}
{"name":"§3.4 stringify -45","template":"{[ v ]}","data":{"v":-45},"expected":"-45"}
{"name":"§3.4 stringify null","template":"{[ v ]}","data":{"v":null},"error":"TypeError"}
{"name":"§3.4 stringify true","template":"{[ v ]}","data":{"v":true},"error":"TypeError"}
{"name":"§3.4 stringify false","template":"{[ v ]}","data":{"v":false},"error":"TypeError"}
{"name":"§3.4 stringify []","template":"{[ v ]}","data":{"v":[]},"error":"TypeError"}
{"name":"§3.4 stringify {}","template":"{[ v ]}","data":{"v":{}},"error":"TypeError"}
```

##### 設計意図

NatsuzoraではルートのJSONオブジェクトは表示のために渡される情報であるため、本来値としてはStringまたはIntergerだけあれば十分なはずである。
そのため、NatsuzoraではNull、Boolean、Array、Mapは誤って渡されたものとみなす。
Integerすら許さない方針も検討したが、カンマ等を入れなければ文字列化した結果が自明な上、文字列化の手間が煩雑だったため許すことにした。

`null`や`false`を渡された場合に`""`や`"false"`といった文字列と解釈することも考えられるが、そうしたいのであればJSONオブジェクトを生成・加工するタイミングで`""`や`"false"`にするべきである。

## 4. 構文 (Syntax)

### 4.1 タグの種類と例

Natsuzoraテンプレートは、以下の種類のタグをサポートする。

| 種類         | 例                       | 説明                               |
|--------------|--------------------------|------------------------------------|
| 変数展開     | `{[ user.name ]}`        | HTMLエスケープして値を出力         |
| 変数修飾子   | `{[ user.name? ]}`       | nullや空文字列の扱いを制御         |
| ifブロック   | `{[#if logged_in]}`      | 条件によって内容を評価             |
| unlessブロック | `{[#unless logged_in]}`  | 条件が偽の場合に内容を評価         |
| eachブロック | `{[#each items as item]}`| 配列の要素を繰り返し評価           |
| elseタグ     | `{[#else]}`              | ifブロックの代替内容を定義         |
| unsecure出力 | `{[!unsecure html_content]}` | HTMLエスケープせず値を出力       |
| include      | `{[!include /c/header]}` | 別ファイルを読み込み評価           |
| コメント     | `{[% This is a comment ]}` | テンプレート中にコメントを記述   |
| デリミタエスケープ | `{[{]}`            | リテラルの`{[`を出力               |
| ブロック終了 | `{[/if]}`               | ブロックの終わりを示す             |

### 4.2 構文規則 (EBNF)

<!-- bnf: * -->
```bnf
OPEN ::= "{["
CLOSE ::= "]}"
HASH ::= "#"
SLASH ::= "/"
EQUAL ::= "="
EXCLAIM ::= "!"
PERCENT ::= "%"
DASH ::= "-"
DOT ::= "."
QUESTION ::= "?"
LBRACE ::= "{"
KW_IF ::= "if"
KW_UNLESS ::= "unless"
KW_EACH ::= "each"
KW_AS ::= "as"
KW_IN ::= "in"
KW_OF ::= "of"
KW_ELSE ::= "else"
KW_TRUE ::= "true"
KW_FALSE ::= "false"
KW_NULL ::= "null"
KW_UNSECURE ::= "unsecure"
KW_INCLUDE ::= "include"
RESERVED ::= KW_IF
  | KW_UNLESS
  | KW_ELSE
  | KW_EACH
  | KW_AS
  | KW_IN
  | KW_OF
  | KW_UNSECURE
  | KW_TRUE
  | KW_FALSE
  | KW_NULL
  | KW_INCLUDE  (* 予約語。識別子にできない *)
WS ::= (" " | "\t" | "\r" | "\n")+
IDENT_START ::= "A".."Z" | "a".."z"
IDENT_CONT ::= IDENT_START | "0".."9" | "_"
IDENT ::= (IDENT_START IDENT_CONT*) - RESERVED  (* 予約語は識別子にできない *)
PATH ::= IDENT (DOT IDENT)*
MODIFIER ::= QUESTION | EXCLAIM
NAME_SEGMENT ::= IDENT_START IDENT_CONT*  (* 予約語でもよい *)
NAME ::= SLASH NAME_SEGMENT (SLASH NAME_SEGMENT)*
TEXT ::= NOT_CONTAINING("{[")  (* `{[` は、デリミタエスケープとしてだけ現れる *)
TAG_OPEN ::= OPEN DASH?
TAG_CLOSE ::= DASH? CLOSE
TEMPLATE ::= NODES
NODES ::= TEXT? (TAG_NODE TEXT?)*  (* テキストは続けて並ばない *)
TAG_NODE ::= VAR_NODE
  | IF_BLOCK
  | UNLESS_BLOCK
  | EACH_BLOCK
  | UNSECURE_OUTPUT
  | INCLUDE_NODE
  | COMMENT
  | DELIMITER_ESCAPE
VAR_NODE ::= TAG_OPEN VAR TAG_CLOSE
VAR ::= WS? PATH MODIFIER? WS?
IF_BLOCK ::= IF_OPEN NODES IF_ELSE_PART? IF_CLOSE
IF_OPEN ::= TAG_OPEN HASH WS? KW_IF WS+ EXPR WS? TAG_CLOSE
IF_CLOSE ::= TAG_OPEN SLASH WS? KW_IF WS? TAG_CLOSE
IF_ELSE_PART ::= ELSE_OPEN NODES
ELSE_OPEN ::= TAG_OPEN HASH WS? KW_ELSE WS? TAG_CLOSE
UNLESS_BLOCK ::= UNLESS_OPEN NODES UNLESS_CLOSE
UNLESS_OPEN ::= TAG_OPEN HASH WS? KW_UNLESS WS+ EXPR WS? TAG_CLOSE
UNLESS_CLOSE ::= TAG_OPEN SLASH WS? KW_UNLESS WS? TAG_CLOSE
EACH_BLOCK ::= EACH_OPEN NODES EACH_CLOSE
EACH_OPEN ::= TAG_OPEN HASH WS? KW_EACH WS+ EXPR WS+ KW_AS WS+ IDENT WS? TAG_CLOSE
EACH_CLOSE ::= TAG_OPEN SLASH WS? KW_EACH WS? TAG_CLOSE
UNSECURE_OUTPUT ::= TAG_OPEN UNSECURE_EXPR TAG_CLOSE
UNSECURE_EXPR ::= EXCLAIM KW_UNSECURE WS+ PATH WS?
INCLUDE_NODE ::= TAG_OPEN INCLUDE TAG_CLOSE
INCLUDE ::= EXCLAIM KW_INCLUDE WS+ NAME INCLUDE_ARGS? WS?
INCLUDE_ARGS ::= (WS+ INCLUDE_ARG)+  (* 引数名は重複できない（`constraints`） *)
INCLUDE_ARG ::= IDENT WS? EQUAL WS? PATH
COMMENT ::= TAG_OPEN PERCENT COMMENT_CONTENT TAG_CLOSE
COMMENT_CONTENT ::= NOT_CONTAINING("]}")  (* `]}` の直前の `-` は、内容でなく TAG_CLOSE の一部として読む *)
DELIMITER_ESCAPE ::= OPEN LBRACE CLOSE
EXPR ::= PATH
```

##### 注
- この文法ブロックは、`bnf.md` の文法ブロックと同じもので、`formal/Natsuzora/Spec/Bnf.lean` の値から `formal/gen_bnf.rb` が書き出す。手で直さない。表記は `bnf.md` の「表記」を参照。
- `TAG_OPEN` の `DASH?` はオプションの空白制御フラグ（trim）を表す。`TAG_CLOSE` も同様。
- `COMMENT` および `DELIMITER_ESCAPE`（`{[{]}`）はLexerレベルで処理され、ASTには出現しない（文法上は `TAG_NODE` の 1 つ）。
- 引数名の重複の禁止（4.6.2.1）は、文脈自由文法では書けないので、文法の外の制約とする（`bnf.md` の追加制約 (3)）。

### 4.3 テキストと空白制御

タグ以外の部分はテキストノードとしてそのまま出力される。 <!-- rule: lex.text-verbatim -->

#### 4.3.1 左 trim `{[-`

左 trim は、タグ直前のテキストの「同一行上の末尾部分」が空白（スペース / タブ）のみの場合にだけ適用する。 <!-- rule: trim.left -->

##### 手順(参考アルゴリズム)

1. 直前のテキストノードを取得する。
2. そのテキストの「直近の改行以降」を末尾区間として取り出す。
3. 末尾区間が空白のみなら、その区間を削除する。
4. 末尾区間に非空白文字が含まれる場合は何もしない。

##### 例

`line1\n  {[-` → `line1\n`（末尾区間 `"  "` が空白のみなので削除）

#### 4.3.2 右 trim `-]}`

右 trim は、タグ直後のテキストに続く同一行部分が「空白のみ＋改行」のときだけ適用する。 <!-- rule: trim.right -->

##### 手順(参考アルゴリズム)

1. タグ直後のテキスト先頭のスペース / タブを読み飛ばす。
2. 次が改行なら、その改行1つ（`\n` または `\r\n` または `\r`）を含めて削除する。
3. 次が改行でなければ何もしない。
4. テキストが空白のみで終わる場合は空文字になる。

##### 例

`-]}  \nafter` → `after`（空白＋改行を削除）

上の2つの例を、機械が読める例にしたもの（変数 `x` は空文字列）。

```ntzr-example
{"name":"§4.3.1 left trim example","template":"line1\n  {[- x ]}","data":{"x":""},"expected":"line1\n"}
{"name":"§4.3.2 right trim example","template":"{[ x -]}  \nafter","data":{"x":""},"expected":"after"}
```

#### 4.3.3 trim の適用範囲

trim は変数、ブロック開始/終了、include、コメントの各タグで同じ規則を適用する。trim 記号 `-` 自体は出力に現れない。 <!-- rule: trim.dash-flag -->

trim の対象になるテキストは、タグ（コメントを含む）で区切られたテキストを単位として決まる。 <!-- scope: intro -->
デリミタエスケープ `{[{]}` は、前後のテキストと一続きのテキストに含まれる。

- 左 trim は、それまでに出力したテキストのうち最後の1つに適用する。間にコメントやほかのタグがあっても、その手前のテキストが対象になる。左 trim によってテキストが空になっても、そのテキストは「最後のテキスト」であり続ける。
- 右 trim は、次に現れるテキストに適用する。テキストが現れるまで、間のタグをまたいで持ち越す。
- 右 trim によってテキストが空になると、そのテキストは出力されない。出力されないテキストは「最後のテキスト」に数えないので、あとの左 trim は、さらに手前の、出力されたテキストに適用する。左 trim で空になったテキストは、出力されたままなので、あとの左 trim はそこで止まる（空のテキストには、削るものがない）。 <!-- rule: trim.right-empty --> <!-- rule: trim.left-empty -->
- 「行」の区切りは `\n` と `\r` のどちらも改行として扱う。左 trim の「直近の改行」はこの2つのうち最後に現れたものである。

#### 4.3.4 タグ内部の空白

- `{[`（または `{[-`）とタグ種別文字 (`#`, `/`, `!`, `%`, `{`) の間に空白は許容されない。 <!-- rule: syntax.no-space-after-open -->
  - 正: `{[#if x]}`, `{[!include /card]}`
  - 誤: `{[ #if x]}`, `{[ !include /card]}`
- キーワード（`if`, `each`など）と式の間に少なくとも1つの空白が必要である。
- それ以外の場所（例: `{[ path ]}` の `path` の前後）でも空白が許容される場合がある。

### 4.4 変数展開 (Interpolation)

<!-- bnf: VAR_NODE VAR MODIFIER -->
```bnf
VAR_NODE ::= TAG_OPEN VAR TAG_CLOSE
VAR ::= WS? PATH MODIFIER? WS?
MODIFIER ::= QUESTION | EXCLAIM
```
- `path`で指定された値をコンテキストから解決し、文字列化して出力する。 <!-- rule: var.unresolved -->
- 出力はデフォルトでHTMLエスケープされる (`&`, `<`, `>`, `"`, `'`)。 <!-- rule: escape.html -->
- 変数修飾子: `path` の末尾に修飾子を付与し、`null` や空文字列の扱いを制御できる。 <!-- rule: syntax.modifier -->

| 修飾子 | 構文例 | undefined | null | `""` | 値あり |
|--------|--------|-----------|------|------|--------|
| (なし) | `{[ name ]}` | エラー | エラー | 空出力 | 出力 | <!-- rule: var.modifier-table -->
| `?` | `{[ name? ]}` | エラー | 空出力 | 空出力 | 出力 |
| `!` | `{[ name! ]}` | エラー | エラー | エラー | 出力 |

上の表を、機械が読める例にしたもの（`formal/gen_spec_examples.rb` が Lean の定理にする。書式は `tests/README.md` の共有テストと同じ）。

```ntzr-example
{"name":"§4.4 modifier none on undefined","template":"{[ name ]}","data":{},"error":"UndefinedVariable"}
{"name":"§4.4 modifier ? on undefined","template":"{[ name? ]}","data":{},"error":"UndefinedVariable"}
{"name":"§4.4 modifier ! on undefined","template":"{[ name! ]}","data":{},"error":"UndefinedVariable"}
{"name":"§4.4 modifier none on null","template":"{[ name ]}","data":{"name":null},"error":"TypeError"}
{"name":"§4.4 modifier ? on null","template":"{[ name? ]}","data":{"name":null},"expected":""}
{"name":"§4.4 modifier ! on null","template":"{[ name! ]}","data":{"name":null},"error":"TypeError"}
{"name":"§4.4 modifier none on empty","template":"{[ name ]}","data":{"name":""},"expected":""}
{"name":"§4.4 modifier ? on empty","template":"{[ name? ]}","data":{"name":""},"expected":""}
{"name":"§4.4 modifier ! on empty","template":"{[ name! ]}","data":{"name":""},"error":"TypeError"}
{"name":"§4.4 modifier none on value","template":"{[ name ]}","data":{"name":"x"},"expected":"x"}
{"name":"§4.4 modifier ? on value","template":"{[ name? ]}","data":{"name":"x"},"expected":"x"}
{"name":"§4.4 modifier ! on value","template":"{[ name! ]}","data":{"name":"x"},"expected":"x"}
```

##### 設計意図

`?`や`!`はJSONを適切に加工するプロセスを経れば不要になるはずだが、ArrayやMapの要素にまで加工をするのは適切ではないという判断により導入した。

##### 正例/誤例

- 正: `{[ user.name ]}`, `{[ value? ]}`, `{[ value! ]}`
- 誤: `{[ .name ]}`（パスの先頭にドット）、`{[ value!? ]}`（修飾子の重複）

### 4.5 制御構文と特殊タグ

#### 4.5.1 if / unless ブロック

<!-- bnf: IF_BLOCK IF_ELSE_PART UNLESS_BLOCK -->
```bnf
IF_BLOCK ::= IF_OPEN NODES IF_ELSE_PART? IF_CLOSE
IF_ELSE_PART ::= ELSE_OPEN NODES
UNLESS_BLOCK ::= UNLESS_OPEN NODES UNLESS_CLOSE
```
- `if`: パスがTruthyならthen節を、Falsyならelse節（存在すれば）を評価する。 <!-- rule: if.branch -->
- `unless`: パスがFalsyの場合のみ内部を評価する。`else`節は持てない。 <!-- rule: unless.body -->
- `else if` は存在しない。 <!-- rule: syntax.if-else -->

##### 設計意図

`unless`は否定演算子を導入する代わりに追加された。
`unless`の`else`節は、`if`の`else`節があれば等価な表現が可能でもあるので不許可とした。
`else if`はないが`else`節内に`if`を書くことは可能である。

##### 正例/誤例

- 正: `{[#if x]}A{[#else]}B{[/if]}`
- 誤: `{[#else]}A{[/if]}`（`else`が`if`ブロック外）

#### 4.5.2 each ブロック

<!-- bnf: EACH_BLOCK EACH_OPEN -->
```bnf
EACH_BLOCK ::= EACH_OPEN NODES EACH_CLOSE
EACH_OPEN ::= TAG_OPEN HASH WS? KW_EACH WS+ EXPR WS+ KW_AS WS+ IDENT WS? TAG_CLOSE
```
- パスの評価結果はArrayでなければならない。 <!-- rule: each.array-only -->
- ループごとに新しいローカルスコープを作成し、要素を `as` で指定された変数名に束縛する。 <!-- rule: each.order -->

##### 設計意図

Mapにはパスによるアクセスが可能だが、Arrayのインデックスアクセスは記述できない。
そのため、`each`ブロックと組み合わせるのが実質的にArrayの唯一の利用法となっている。

##### 正例/誤例

- 正: `{[#each items as item]}{[ item ]}{[/each]}`
- 誤: `{[#each items]}{[/each]}`（`as`と束縛名が欠落）

#### 4.5.3 unsecure (エスケープなし出力)

<!-- bnf: UNSECURE_OUTPUT UNSECURE_EXPR -->
```bnf
UNSECURE_OUTPUT ::= TAG_OPEN UNSECURE_EXPR TAG_CLOSE
UNSECURE_EXPR ::= EXCLAIM KW_UNSECURE WS+ PATH WS?
```
- `path`の値をHTMLエスケープせずに出力する。`path`で示すテキストファイルの内容が適切ではない場合、生成結果はHTMLとして正しい文書にならない危険性がある。使用には注意が必要である。 <!-- rule: unsecure.raw -->
- `unsecure` は通常の安全境界を外す構文であるため、テンプレート作成者は信頼済みHTMLにだけ使用し、ユーザー入力由来の値を渡す場合は呼び出し側でサニタイズ済みでなければならない。 <!-- rule: unsecure.no-raw-data -->

##### 設計意図

HTMLのフラグメントを直接埋め込む際に使用する。

##### 正例/誤例

- 正: `{[!unsecure html ]}`
- 誤: `{[ !unsecure html ]}`（`{[`と`!`の間に空白）

#### 4.5.4 コメント

<!-- bnf: COMMENT COMMENT_CONTENT -->
```bnf
COMMENT ::= TAG_OPEN PERCENT COMMENT_CONTENT TAG_CLOSE
COMMENT_CONTENT ::= NOT_CONTAINING("]}")  (* `]}` の直前の `-` は、内容でなく TAG_CLOSE の一部として読む *)
```
- `{[%` から `]}` までの内容は完全に無視され、出力に含まれない。 <!-- rule: lex.comment-skipped -->
- コメント開始記号 `%` の前に空白を置くことはできない（`{[ %` は不正）。
- コメント内容は字句解析されず生のまま読み飛ばされる。`%` 以降、最初に出現する `]}`で終端し、それまでの任意の文字（記号、改行、`{[` を含む）を許容する。
- `]}` の直前の文字が `-` の場合、その `-` は常に右 trim フラグとして解釈され、内容には含まれない。したがってコメント内容は文字 `-` で終わることができない（`{[%-]}` は空内容＋右 trim のコメント）。
- `]}` が現れる前に入力が終了した場合は構文エラー（閉じられていないコメント）とする。
- 空白制御（trim）との併用が可能である:
  - 左 trim 付き: `{[-% ... ]}`
  - 右 trim 付き: `{[% ... -]}`
  - 両側 trim 付き: `{[-% ... -]}`

##### 正例/誤例

- 正: `{[% comment ]}`, `{[-% c -]}`, `{[% <div class="x">, {y: [1]}. ]}`
- 誤: `{[ % comment ]}`（`{[`と`%`の間に空白）、`{[% comment`（閉じられていない）

#### 4.5.5 include (構文)

<!-- bnf: INCLUDE_NODE INCLUDE INCLUDE_ARGS INCLUDE_ARG -->
```bnf
INCLUDE_NODE ::= TAG_OPEN INCLUDE TAG_CLOSE
INCLUDE ::= EXCLAIM KW_INCLUDE WS+ NAME INCLUDE_ARGS? WS?
INCLUDE_ARGS ::= (WS+ INCLUDE_ARG)+  (* 引数名は重複できない（`constraints`） *)
INCLUDE_ARG ::= IDENT WS? EQUAL WS? PATH
```
- `NAME`: `/`で始まるパーシャルの論理名。`NAME_SEGMENT` をセグメントとして `/` で連結したもの（`bnf.md`）。セグメントは `[A-Za-z][A-Za-z0-9_]*` で、予約語（2.2）も使える（`/layout/each` など）。`_` で始まるセグメント、`.` `..` `\` `//` などは禁止。引数名（`INCLUDE_ARG` の `IDENT`）には予約語を使えない。 <!-- rule: include.name --> <!-- rule: include.name-segment --> <!-- rule: include.arg-name -->
- `INCLUDE_ARG`: `key=value` 形式でパーシャルに渡す引数。`key`は識別子、`value`はパス参照のみ。
- ここに書いた文法は要約で、規範は `bnf.md` である。

##### 設計意図

冒頭に`/`をつける記法としたのは、特定のディレクトリ内のファイルしかアクセスできないといった制限をうまく表現する意味もある。

##### 正例/誤例

- 正: `{[!include /card title=item.title ]}`
- 誤: `{[!include / ]}`（名前が`/`のみ）、`{[ !include /card ]}`（`{[`と`!`の間に空白）

### 4.6 パーシャルの評価

`include` タグは、指定された別のテンプレート（パーシャル）を読み込み、その場で評価・挿入する機能である。評価のフローは以下の通りとなる。 <!-- scope: intro -->

#### 4.6.1 ファイル解決
1. 実装は `include_root` を1つ持つ（例: `shared/`）。
2. `NAME` (`/components/card`など) を `/` で分割し、`include_root` からの相対パスを構築する。
3. 最終セグメントのファイル名の先頭に `_` を付与し、`.ntzr` 拡張子を付ける。
   (例: `{[!include /c/card]}` → `include_root/c/_card.ntzr`)
4. パーシャルとして読み込まれるファイルは、必ず `_` で始まる必要がある。 <!-- rule: include.missing -->

#### 4.6.2 スコープと評価
1. `include` タグの引数 `value` (パス) を、呼び出し元のスコープで評価する。
2. パーシャルのための新しいローカルスコープを作成する。 <!-- rule: include.scope -->
3. 評価した引数の値を、引数名 `key` として新しいスコープに束縛する。
4. パーシャルのAST（抽象構文木）を、この新しいスコープの下で評価する。
5. 呼び出し元のスコープ（親スコープ）の変数も、読み取り専用で参照可能である。 <!-- rule: include.each-shadow -->
6. 評価が完了すると、このローカルスコープは破棄される。 <!-- rule: include.args-private -->

#### 4.6.2.1 評価の順序

`include` タグの評価は、次の順に進み、最初に起きたエラーだけが通知される。
パーシャルの読み込みは、`include` を評価する時点で初めて行うので、評価されない分岐の `include` は、パーシャルがなくても、パーシャルに構文エラーがあっても、エラーにならない。 <!-- rule: include.syntax-at-eval --> <!-- rule: include.lazy -->

1. 循環参照の検査（4.6.3）。 <!-- rule: include.eval-order -->
2. パーシャルの読み込み（見つからなければ Include エラー）と、UTF-8の検査（2.0）、字句と構文の解析（失敗すれば構文エラー）、出力の文脈の解析（4.7。文脈エラー）。
3. 引数の評価（4.6.2 の 1。左から順に行い、未定義参照や型エラーはここで起きる）。 <!-- rule: include.args-order -->
4. パーシャルの評価。

同じ `include` の中で、同じ `key` の引数を2つ書くことはできない（構文エラー）。 <!-- rule: include.dup-args -->

#### 4.6.3 循環参照
includeの呼び出し階層（スタック）を追跡し、同じ `NAME` のパーシャルが再帰的に呼ばれた場合（例: `a.ntzr` が `b.ntzr` を include し、`b.ntzr` が再び `a.ntzr` を include する）、循環参照とみなし実行時エラーとする。 <!-- rule: include.cycle -->

#### 4.6.4 セキュリティ
実装は、解決されたファイルパスが `include_root` ディレクトリ配下にあることを必ず検証しなければならない。パストラバーサル (`../`) やシンボリックリンクによる `include_root` 外へのアクセスは検出し、エラーとしなければならない。 <!-- scope: out -->

### 4.7 出力の文脈 (Output Context)

変数展開（4.4）のエスケープは、展開した値がタグや属性値の外へ出ることを防ぐ。しかし、属性値そのものがスクリプトとして解釈される位置（`onclick` の値、`href` の `javascript:` URL など）、引用符で囲まない属性値、`script` 要素の中では、エスケープだけでは、データからスクリプトが実行されることを防げない。そこで、テンプレートのテキストを HTML として読み、各変数展開がどの位置（出力の文脈）にあるかを、評価の前に決め、変数展開を書ける位置を制限する。文脈はテンプレートのテキストだけで決まり、データによらない。データを検査するのは、URL の属性の値の先頭に置いた変数展開（4.7.4）と、`style` 属性の値の中の変数展開（4.7.5）だけである。属性の分類（4.7.7）は固定で、利用者は、変数展開を書けない属性を足すことと、`data-` で始まる属性を JS の属性として扱わないと指定することだけができる。 <!-- scope: intro -->

この節の規則は、テンプレートの作成者を信頼したうえで、作成者の誤りから、データによるスクリプトの実行を防ぐためのものである。誰から何を守るかは、次の「想定する脅威」に定める。 <!-- scope: intro -->

#### 想定する脅威

この節の検査が、誰から何を守るかを定める。 <!-- scope: out -->

| 関係する者 | 信頼 | 役割 |
|---|---|---|
| テンプレートの作成者 | 信頼する。ただし誤る | テンプレートのテキストと `unsecure`（4.5.3）で、任意の HTML とスクリプトを書ける。検査は、作成者の悪意ではなく、誤りを見つけるためにある |
| データ | 信頼しない | 値は、攻撃者が任意に決められるものとする。攻撃者は、テンプレートと指定を変えられない |
| 呼び出し側（アプリケーション） | 信頼する | 指定（4.7.7 の追加の禁止と `allowed data`）を決める。`unsecure` に渡す値をサニタイズする（4.5.3）。出力を置く場所と配信の仕方を決める |
| 閲覧者 | 守る対象 | 出力を、ブラウザで開く |

守るのは、データによって、閲覧者のブラウザでスクリプトが実行されることである。`unsecure` を使わないテンプレート（パーシャルを含む）の描画が成功したとき、次が成り立つ（Lean の `render_output_safe`、`render_trace_safe`、`url_scheme_sound`、`render_context_data_independent`。出力は、評価のトレースの部品（テンプレートのテキストと、エスケープしたデータ）に分けて読む。`spec/formal.md`）。 <!-- scope: out -->

1. 文脈は、テンプレートのテキストと指定だけで決まり、データによらない。文脈エラーになるテンプレートは、データが何であっても文脈エラーになる。
2. データは、エスケープして、変数展開を書ける位置（4.7.5）にだけ出る。
3. URL の属性の値のスキームは、`http`、`https`、`mailto`、`tel` のどれかか、テンプレートのテキストだけで決まるものである。
4. `style` 属性の値に入るデータは、4.7.5 で許す文字だけでできている。

これらは、この仕様の状態機械（4.7.2）で出力を読んだときの性質である。ブラウザで同じ安全が成り立つには、次の前提が要る。 <!-- scope: out -->

- ブラウザが、HTML の仕様（WHATWG）どおりに出力を読む。
- テンプレートが、状態機械とブラウザの読み方がずれる構成（4.7.7 の設計意図の表）の中に、変数展開を書かない。
- 呼び出し側が、出力を HTML の文書か、その中のテキストの位置に置く。出力を、別の属性値や `script` 要素の中に埋め込まない。出力の文字コードを宣言し、その文字コードで正しく符号化して配信する。
- ページのスクリプトが、`allowed data` に挙げた属性の値や、テキストに出たデータを、HTML やスクリプトとして評価しない。テキストの中の構文（`{{ }}` など）を式として評価するクライアント側の仕組みを使うときは、その構文がデータに現れないことを、呼び出し側が保証する。

次は守らない。 <!-- scope: out -->

- テンプレートの作成者の悪意と、`unsecure` で出した値。
- データが決めるリンク先と読み込み先。データは、`https:` のどの場所も指せる。`a` の `href` だけでなく、`iframe` の `src`、`link` の `href`、`form` の `action` でも同じで、データは、埋め込む文書、スタイルシート、送信先を選べる（`script` の `src` と `base` の `href` には、変数展開を書けない）。必要なら、指定で禁止するか、呼び出し側でデータを検証する。
- 表示する内容。データは、エスケープした文字列として、何でも表示できる。
- HTML 以外の出力（素の XML、JSON、メールの本文など）。

#### 4.7.1 文脈の解析

出力の文脈は、HTML の字句解析の状態（4.7.2）の1つで表す。テンプレートの先頭の文脈はテキストの状態とし、ノードを先頭から順に読んで、状態を次のように進める。 <!-- rule: context.track -->

- テキスト: テキストの文字で、1文字ずつ進める（4.7.2）。
- 変数展開: 状態を変えない。ただし、URL の属性の値の先頭（4.7.4）では、「値の先頭（データのあと）」に進める。エスケープした値は `<` `>` `"` `'` を含まないので、変数展開を書ける位置（4.7.5）では、値がタグや属性値、生テキストを閉じることはない。
- コメント（4.5.4）: 状態を変えない。
- `if` / `unless`: 各節を、ブロックの前の状態から読み、終わりの状態を合わせる（4.7.3）。`else` 節のない `if` と、`unless` では、ブロックの前の状態とも合わせる。合わせられなければ文脈エラーとする。 <!-- rule: context.branch -->
- `each`: ブロックの前の状態を S とし、S から本体を読んだ状態と S を合わせたものを S1 とする。S1 から本体を読んだ状態と S1 を合わせたものが S1 でなければ、文脈エラーとする。ブロックのあとの状態は S1 である（本体を何回繰り返しても、状態は S1 から変わらない）。本体の中の変数展開の、評価の時点の検査（4.7.4）は、S1 から読んだときの状態で行う。 <!-- rule: context.each -->
- `unsecure` と `include`: 4.7.6。

解析は、テンプレートとパーシャルのそれぞれについて、構文解析のあと、評価の前に行う。評価されない分岐や、繰り返さない `each` の本体も解析する。解析で見つかった文脈エラーは、データによらず通知される（6）。 <!-- rule: context.static -->

#### 4.7.2 状態の遷移

状態の遷移は、HTML の字句解析（WHATWG HTML の tokenization）を簡単にしたもので、次の表のとおりである。空白はタブ、LF、FF、CR、空白（U+0020）、英字は ASCII の英字で、要素名と属性名は、ASCII の大文字を小文字にして持つ。タグの中の状態は、要素名も持つ。表にない文字は「その他」の行に従う。 <!-- rule: context.states -->

| 状態 | 文字 | 次の状態 |
|------|------|----------|
| テキスト | `<` | タグの開始 |
| タグの開始 | 英字 / `/` / `!` / `?` / `<` / その他 | 開始タグの要素名 / 終了タグの開始 / マークアップ宣言 / 不正なコメント / タグの開始 / テキスト |
| 終了タグの開始 | 英字 / `>` / その他 | 終了タグの要素名 / テキスト / 不正なコメント |
| 要素名 | 空白 / `/` / `>` / その他 | 属性の間 / 属性の間 / タグの終わり / 要素名に足す |
| 属性の間 | 空白 / `/` / `>` / その他 | 属性の間 / 属性の間 / タグの終わり / 属性名 |
| 属性名 | 空白 / `/` / `>` / `=` / その他 | 属性名のあと / 属性の間 / タグの終わり / 値の前 / 属性名に足す |
| 属性名のあと | 空白 / `/` / `>` / `=` / その他 | 属性名のあと / 属性の間 / タグの終わり / 値の前 / 新しい属性名 |
| 値の前 | 空白 / `"` / `'` / `>` / その他 | 値の前 / `"` で囲んだ値 / `'` で囲んだ値 / タグの終わり / 引用符で囲まない値 |
| 引用符で囲んだ値 | 開いた引用符 / その他 | 属性の間 / 値に足す |
| 引用符で囲まない値 | 空白 / `>` / その他 | 属性の間 / タグの終わり / 引用符で囲まない値 |
| マークアップ宣言（`<!` のあと） | `--` / それ以外 | コメント / 一致しなくなった文字から不正なコメント |
| 不正なコメント | `>` / その他 | テキスト / 不正なコメント |
| コメント | `-->`、`--!>` の `>`、`<!-->`、`<!--->` の `>` | テキスト |
| 生テキスト（要素名 `name`） | `</name` に続く空白 / `/` / `>` | 属性の間（終了タグ） / 属性の間（終了タグ） / テキスト |

次の 2 つの図は、上の表を図にしたものである（規範は表）。同じ状態に留まる遷移（要素名や属性名に文字を足す、値の中の文字など）は省いた。図 1 はタグの外、図 2 はタグの中である。 <!-- scope: cont -->

図 1：タグの外。「タグの中」は図 2 で、生テキストからの終了タグは、図 2 の「属性の間」に入る。 <!-- scope: cont -->

```mermaid
stateDiagram-v2
    state "テキスト" as Data
    state "タグの開始" as TagOpen
    state "終了タグの開始" as EndTagOpen
    state "マークアップ宣言" as Markup
    state "不正なコメント" as Bogus
    state "コメント" as Comment
    state "タグの中（図 2）" as Tag
    state "生テキスト（要素名 name）" as Raw
    state "終わらない生テキスト" as Plain

    [*] --> Data
    Data --> TagOpen : #lt;
    TagOpen --> Tag : 英字（開始タグ）
    TagOpen --> EndTagOpen : /
    TagOpen --> Markup : !
    TagOpen --> Bogus : ?
    TagOpen --> Data : その他
    EndTagOpen --> Tag : 英字（終了タグ）
    EndTagOpen --> Data : #gt;
    EndTagOpen --> Bogus : その他
    Markup --> Comment : #45;#45;
    Markup --> Bogus : それ以外
    Bogus --> Data : #gt;
    Comment --> Data : #45;#45;#gt; など
    Tag --> Data : タグの終わり（終了タグ、ほかの要素）
    Tag --> Raw : タグの終わり（script、style など）
    Tag --> Plain : タグの終わり（plaintext）
    Raw --> Tag : #lt;/name に続く空白、/（終了タグ）
    Raw --> Data : #lt;/name#gt;
```

図 2：タグの中。要素名、属性の間、属性名、属性名のあと、値の前、引用符で囲まない値で `>` を読むと、タグの終わり（図 1）になる。 <!-- scope: cont -->

```mermaid
stateDiagram-v2
    state "要素名" as Name
    state "属性の間" as Between
    state "属性名" as AttrName
    state "属性名のあと" as AfterAttrName
    state "値の前" as BeforeValue
    state "引用符で囲んだ値" as Quoted
    state "引用符で囲まない値" as Unquoted

    [*] --> Name : 英字
    Name --> Between : 空白、/
    Between --> AttrName : その他
    AttrName --> AfterAttrName : 空白
    AttrName --> Between : /
    AttrName --> BeforeValue : =
    AfterAttrName --> BeforeValue : =
    AfterAttrName --> Between : /
    AfterAttrName --> AttrName : その他（新しい属性名）
    BeforeValue --> Quoted : #quot; か '
    BeforeValue --> Unquoted : その他
    Quoted --> Between : 開いた引用符
    Unquoted --> Between : 空白
```

「属性の間」は、WHATWG の「属性名の前」「自己終了」「引用符で囲んだ値のあと」をまとめたものである（どれも、そのあとの文字を同じように読む）。 <!-- scope: cont -->

「タグの終わり」は、開始タグの要素名が `script`、`style`、`textarea`、`title`、`xmp`、`iframe`、`noembed`、`noframes` のどれかなら、その要素の生テキスト（終了タグ `</要素名` までタグを認識しない。大文字と小文字は区別しない）、`plaintext` なら終わらない生テキスト、それ以外はテキストである。`noscript` は、生テキストにしない（中身を、ほかの要素と同じように読む。設計意図）。 <!-- rule: context.raw-text -->

#### 4.7.3 状態を合わせる

分岐と繰り返しの終わりで、2つの状態を次のように合わせる。 <!-- rule: context.join -->

- 同じ状態なら、その状態。
- どちらも同じ要素の同じ URL の属性の、同じ引用符の値の中で、値の中の位置（4.7.4）だけが違うなら、その値の「値の先頭（データのあと）」。
- それ以外は、合わせられない（文脈エラー）。

#### 4.7.4 URL の属性の値

URL に分類した属性（4.7.7）の、引用符で囲んだ値の状態は、値の中の位置として、次の3つのどれかを持つ。値の始まりは、空の接頭辞を持つ値の先頭である。 <!-- rule: context.url-prefix -->

- 値の先頭（接頭辞 `p`）: スキームがまだ決まっていない。`p` はそこまでのテンプレートのテキストである。
- 値の先頭（データのあと）: 変数展開よりあとで、スキームが決まったとは言えない。
- 確定: スキーム（または相対 URL であること）がテンプレートのテキストで決まった。

値の先頭では、テンプレートのテキストの文字を、次のように読む。 <!-- scope: cont -->

- タブ、LF、CR は読み飛ばす。空の接頭辞を持つ値の先頭では、制御文字と空白（U+0000〜U+0020）も読み飛ばす。 <!-- scope: cont -->
- `/`、`\`、`?`、`#` で確定に進む。接頭辞を持つ値の先頭では、`:` でも確定に進む（テンプレートがスキームを書いた）。
- データのあとの `:` と、どちらの値の先頭でも `&` は、文脈エラーとする（文字参照で、テンプレートのテキストがスキームを作れるため）。
- それ以外の文字は、接頭辞を持つ値の先頭では、ASCII の大文字を小文字にして接頭辞に足し、データのあとでは読み飛ばす。

値の先頭に置いた変数展開は、評価の時点で、文字列化した値（エスケープする前の値）を検査する。値からタブ、LF、CR を除き、ASCII の大文字を小文字にする。接頭辞 `p` を持つ値の先頭では `p` と値をつないだもの（`p` が空なら、先頭の U+0000〜U+0020 も除く）、データのあとでは値だけを見て、`:`、`/`、`\`、`?`、`#` のうち最初に現れる文字が `:` なら、次のときに文脈エラーとする。 <!-- rule: context.url -->

- 接頭辞を持つ値の先頭では、`:` の前の部分（スキーム）が、`http`、`https`、`mailto`、`tel` のどれでもないとき。
- データのあとでは、いつも（スキームの前半がわからないため）。

それ以外（相対 URL か、許すスキーム）は出力する。 <!-- scope: cont -->

#### 4.7.5 変数展開を書ける位置

変数展開は、次の状態でだけ書ける。それ以外の状態では、文脈エラーとする。 <!-- rule: context.var -->

- テキスト、不正なコメント。
- 生テキスト。ただし `script` と `style` を除く。また、終了タグの途中（`</name` の一部を読んだところ、`</te{[ x ]}xtarea>` など）を除く。データが空でなければ、ブラウザはそこで終了タグを読むのをやめるが、空なら続けるので、どちらとも決まらないためである。
- 引用符で囲んだ属性値。ただし、JS の属性と、追加で禁止した属性（4.7.7）を除く。URL の属性の値の先頭では、4.7.4 の検査に通ったときだけ出力する。`style` 属性の値では、次の検査に通ったときだけ出力する。

`style` 属性の値の中の変数展開は、評価の時点で、文字列化した値（エスケープする前の値）を検査し、ASCII の英字と数字、空白（U+0020）、`#`、`%`、`.`、`,`、`-`、`_` 以外の文字を含めば、文脈エラーとする。データは、プロパティの値（`color: {[ c ]};` の `#aabbcc` や `red`、`width: {[ w ]}%` の `50`）だけを作れ、宣言（`;`、`:`）、関数（`(`）、コメント（`/`）、文字列（引用符）、エスケープ（`\`）を作れない。 <!-- rule: context.css -->

タグの中の、引用符で囲んだ値の外（要素名、属性名、引用符で囲まない値など）、タグの開始、終了タグの開始、マークアップ宣言、HTML のコメント、`script` と `style` の生テキストには、変数展開を書けない（文脈エラー）。 <!-- rule: context.in-tag -->

#### 4.7.6 unsecure と include

`unsecure`（4.5.3）は、テキストの状態でだけ書ける（それ以外は文脈エラー）。出力は検査せず、状態を変えない。`unsecure` で出力する HTML 片は、テキストの状態で始まりテキストの状態で終わるもの（閉じた HTML 片）でなければならず、それを保証するのは呼び出し側である。 <!-- rule: context.unsecure -->

`include` は、テキストの状態でだけ書ける（それ以外は文脈エラー）。パーシャルは、テキストの状態から解析し（4.7.1）、終わりの状態がテキストでなければ、文脈エラーとする。この解析は、パーシャルを読み込んで構文解析したあとに行う（4.6.2.1 の 2）。`include` は状態を変えない。 <!-- rule: context.include -->

#### 4.7.7 属性の分類

引用符で囲んだ属性値の状態は、属性の分類（JS、URL、`style`、普通のどれか）を持つ。分類は、値の引用符を開いた時点で、要素名 `e` と属性名 `n`（どちらも ASCII の大文字を小文字にしたもの）と、JS の属性として扱わない `data-` 属性の指定（下の `allowed data`）から、次の順に決める。 <!-- rule: context.attr-kind -->

1. 比べる名前 `m` を作る。`n` が `data-` で始まれば、それを除いたもの。そうでなく `n` が `:` を含めば、最初の `:` より後ろ（`xlink:href` なら `href`）。どちらでもなければ `n`。
2. JS の属性：`n` か `m` が `on` で始まるか、`srcdoc`、`to`、`from`、`values`、`by` のどれかであるか、`e` と `n` の組か `e` と `m` の組が、`script` の `src`、`script` の `href`、`base` の `href` のどれかである。
3. URL の属性：`n` か `m` が、`action`、`background`、`cite`、`classid`、`codebase`、`data`、`dynsrc`、`formaction`、`href`、`icon`、`longdesc`、`lowsrc`、`manifest`、`poster`、`src` のどれかであるか、`m` が `src`、`uri`、`url` のどれかを含むか、`n` が `xmlns:` で始まる。
4. `style` の属性：`n` か `m` が `style` である。
5. それ以外は、普通の属性。

JS の属性は、値がスクリプトとして実行されるもの（イベントハンドラ、`srcdoc` の文書、SVG のアニメーションが書き換える値）と、読み込むスクリプトの場所を決めるもの（`script` の `src`、`base` の `href`）である。`data-` を除いて比べるので、`data-to` や `data-from`、`data-by`、`data-values`、`data-on...` も JS の属性になる。これらを単なるデータの名前として使うときは、指定で外せる（下の `allowed data`）。 <!-- scope: cont -->

実装は、描画の API の引数で、追加で禁止する属性と、JS の属性として扱わない `data-` 属性を受け取れるようにしなければならない。追加で禁止する指定は、名前の一覧と、接頭辞の一覧の 2 つで、`n` か `m` が名前のどれかと一致するか、接頭辞のどれかで始まる属性の値には、変数展開を書けない（文脈エラー）。名前と接頭辞は、ASCII の大文字を小文字にして比べる。この指定は、属性の分類を変えない（URL の属性を指定しても、値の位置は 4.7.4 のとおりに読む）。追加の禁止は、分類や検査を緩めることはできない。 <!-- rule: context.policy -->

JS の属性として扱わない `data-` 属性の指定（`allowed data`）は、名前の一覧である。名前が `data-` で始まり、一覧のどれかと一致する属性（ASCII の大文字を小文字にして比べる）は、JS の属性（4.7.7 の 2）として扱わず、3 以降の規則で分類する。`data-` で始まらない名前は効果がない。したがって、`onclick`、`srcdoc`、`script` の `src`、`base` の `href` は指定できない。指定した属性が URL の属性の名前などにも当たるときは、その分類の規則（4.7.4、4.7.5）が残る（`data-onurl` を指定すれば、URL の属性になる。指定しなければ JS の属性で、値のテンプレートのテキストを URL として読まない）。追加で禁止した属性でもあるときは、禁止が優先する。ブラウザは `data-` 属性を実行しないので、指定は、その属性の値をスクリプトが式として評価しない、という利用者の宣言である。 <!-- rule: context.allow-data -->

共有テスト（`tests/`）は、指定（`forbid` と `allow`、`tests/README.md`）がなければ、追加の禁止も許可もなしで実行する。 <!-- scope: out -->

```ntzr-example
{"name":"§4.7 text","template":"<p>{[ x ]}</p>","data":{"x":"<b>"},"expected":"<p>&lt;b&gt;</p>"}
{"name":"§4.7 quoted attribute","template":"<a title=\"{[ x ]}\">","data":{"x":"a\"b"},"expected":"<a title=\"a&quot;b\">"}
{"name":"§4.7 textarea","template":"<textarea>{[ x ]}</textarea>","data":{"x":"</textarea>"},"expected":"<textarea>&lt;/textarea&gt;</textarea>"}
{"name":"§4.7 event handler","template":"<a onclick=\"{[ x ]}\">","data":{"x":"f()"},"error":"ContextError"}
{"name":"§4.7 unquoted attribute","template":"<a title={[ x ]}>","data":{"x":"t"},"error":"ContextError"}
{"name":"§4.7 script element","template":"<script>{[ x ]}</script>","data":{"x":"1"},"error":"ContextError"}
{"name":"§4.7 html comment","template":"<!-- {[ x ]} -->","data":{"x":"1"},"error":"ContextError"}
{"name":"§4.7 script src","template":"<script src=\"{[ x ]}\"></script>","data":{"x":"/a.js"},"error":"ContextError"}
{"name":"§4.7 javascript url","template":"<a href=\"{[ x ]}\">","data":{"x":" JavaScript:alert(1)"},"error":"ContextError"}
{"name":"§4.7 data url","template":"<img src=\"{[ x ]}\">","data":{"x":"data:text/html,x"},"error":"ContextError"}
{"name":"§4.7 https url","template":"<a href=\"{[ x ]}\">","data":{"x":"https://example.com/"},"expected":"<a href=\"https://example.com/\">"}
{"name":"§4.7 relative url with a colon","template":"<a href=\"{[ x ]}\">","data":{"x":"a/b:c"},"expected":"<a href=\"a/b:c\">"}
{"name":"§4.7 relative url","template":"<a href=\"/u/{[ x ]}\">","data":{"x":"javascript:alert(1)"},"expected":"<a href=\"/u/javascript:alert(1)\">"}
{"name":"§4.7 prefix in the template","template":"<a href=\"ja{[ x ]}\">","data":{"x":"vascript:alert(1)"},"error":"ContextError"}
{"name":"§4.7 scheme after the data","template":"<a href=\"{[ x ]}script:alert(1)\">","data":{"x":"java"},"error":"ContextError"}
{"name":"§4.7 character reference before the data","template":"<a href=\"&#x6A;ava{[ x ]}\">","data":{"x":"script:alert(1)"},"error":"ContextError"}
{"name":"§4.7 optional attribute","template":"<a {[#if a]}class=\"c\"{[/if]} title=\"{[ x ]}\">","data":{"a":false,"x":"t"},"expected":"<a  title=\"t\">"}
{"name":"§4.7 branches in different places","template":"<a {[#if a]}title=\"{[#else]}href=\"{[/if]}{[ x ]}\">","data":{"a":true,"x":"t"},"error":"ContextError"}
{"name":"§4.7 each body not run","template":"{[#each xs as x]}{[ x ]}<a {[/each]}","data":{"xs":[]},"error":"ContextError"}
{"name":"§4.7 each in a url","template":"<a href=\"{[#each xs as x]}{[ x ]}{[/each]}\">","data":{"xs":["a","b:c"]},"error":"ContextError"}
{"name":"§4.7 style value","template":"<div style=\"color: {[ x ]};\">","data":{"x":"#aabbcc"},"expected":"<div style=\"color: #aabbcc;\">"}
{"name":"§4.7 style declaration","template":"<div style=\"color: {[ x ]}\">","data":{"x":"red; position: fixed"},"error":"ContextError"}
{"name":"§4.7 style function","template":"<div style=\"background: {[ x ]}\">","data":{"x":"url(https://example.com/)"},"error":"ContextError"}
{"name":"§4.7 data attribute for a script","template":"<button data-id=\"{[ x ]}\">","data":{"x":"a\"b"},"expected":"<button data-id=\"a&quot;b\">"}
{"name":"§4.7 data attribute as url","template":"<a data-href=\"{[ x ]}\">","data":{"x":"javascript:alert(1)"},"error":"ContextError"}
{"name":"§4.7 custom url attribute","template":"<a data-image-url=\"{[ x ]}\">","data":{"x":"javascript:alert(1)"},"error":"ContextError"}
{"name":"§4.7 xlink href","template":"<svg><a xlink:href=\"{[ x ]}\">","data":{"x":"javascript:alert(1)"},"error":"ContextError"}
{"name":"§4.7 unsecure in an attribute","template":"<a title=\"{[!unsecure x ]}\">","data":{"x":"t"},"error":"ContextError"}
{"name":"§4.7 noscript content","template":"<noscript>{[ x ]}</noscript>","data":{"x":"<b>"},"expected":"<noscript>&lt;b&gt;</noscript>"}
{"name":"§4.7 unquoted attribute in noscript","template":"<noscript><img src={[ x ]}></noscript>","data":{"x":"a"},"error":"ContextError"}
{"name":"§4.7 javascript url in noscript","template":"<noscript><iframe src=\"{[ x ]}\"></iframe></noscript>","data":{"x":"javascript:alert(1)"},"error":"ContextError"}
```

##### 設計意図

値をエスケープするだけでは、属性経由のスクリプトの実行を防げない。`<a onclick="{[ x ]}">` では、ブラウザが `&quot;` などの文字参照を戻してからスクリプトとして解釈する。`<a href="{[ url ]}">` では、`javascript:` で始まる URL がクリックで実行される。`<div class={[ x ]}>` では、値に空白を入れて、別の属性（`onmouseover=...`）を書ける。`script` 要素の中では、値はそのままスクリプトになる。

文脈を評価の前に決められるのは、エスケープした値が `<` `>` `"` `'` を含まず、書ける位置では HTML の構造を変えないからである。HTML のコメントだけは、値の `--` とテンプレートの `>` で閉じられるので、書ける位置から外した。評価の前に決めるので、評価されない分岐の中の誤りも見つかり、評価の時の検査は URL の先頭だけで済む。

状態機械は HTML の字句解析の簡略版で、ブラウザと完全には一致しない。文字参照を戻さない。木の構築が字句解析を切り替える場合を区別しない。要素の入れ子も追わない（状態は、いま読んでいるタグか生テキストだけを持ち、親の要素を持たない）。テンプレートを書くのは信頼できる作成者で、攻撃はデータから来るので、テンプレートに直接書いた HTML が通常の HTML である限り、ずれは起きない。テンプレート自体にこのようなずれを起こす HTML を書いたときの安全は、保証しない（「想定する脅威」の前提）。ずれが分かっているものは、次の表のとおりである。

| 構成 | ブラウザの読み方 | この仕様の読み方 | ずれると何が起きるか | 対処 |
|------|------------------|------------------|----------------------|------|
| SVG と MathML の中の `title`、`textarea`、`xmp`、`iframe`、`noembed`、`noframes` | 中のタグを、タグとして読む | 生テキスト（終了タグまで、タグを認識しない） | 内側に書いたタグの属性を、検査しない。`<svg><title><a href="{[ x ]}">` は、`javascript:` の URL を通す | SVG の中に変数展開を書かない。必要なら `unsecure` で閉じた SVG の断片を出す |
| SVG と MathML の中の `style` | 中のタグを、タグとして読む | 生テキスト | 変数展開を書けない位置が広がるだけで、安全は損なわない | なし |
| `<![CDATA[ ... ]]>`（SVG と MathML の中） | `]]>` までのテキスト | 不正なコメント（最初の `>` まで） | CDATA の中に生テキストを始めるタグ（`<textarea>` など）を書くと、そのあとの状態がずれ、あとの属性の検査が効かなくなりうる | CDATA を使わない |
| `noscript` の中の、属性値、コメント、生テキストの要素（`textarea` など）の中に書いた `</noscript` | スクリプトが有効なら、そこで `noscript` を閉じる（無効なら閉じない） | 閉じない（属性値、コメント、生テキストの一部） | スクリプトが有効なブラウザで、そのあとの状態がずれる。`<noscript><a title="</noscript><img src=x onerror={[ x ]} ">` は、引用符で囲んだ値と読んで通す | `noscript` の中の属性値、コメント、生テキストの要素に、`</noscript` を書かない |
| `<script>` の中の `<!--<script` | `</script>` で閉じない | `</script>` で閉じる | あとの変数展開を、テキストの位置と読み、書けると判断する | `<script>` の中に、`<!--<script` を書かない |

どの行も、データからは起こせない。起こすのは、テンプレートに書いた HTML である。 

`noscript` の中身は、生テキストにしない。ブラウザは、スクリプトが有効なら `noscript` の中身を生テキストとして読み、無効なら普通の HTML として読む。スクリプトが有効なページでも、`DOMParser` で HTML を解析すると、無効なときの読み方になる（`template` 要素の中身も、ブラウザによってはそう読む）。そうして読んだ要素をページに差し込むと、`noscript` の中の `<img src={[ x ]}>` や `<iframe src="{[ x ]}">` に入れたデータから、スクリプトが実行される（ページの切り替えを、この方法で行うライブラリがある）。そこで、中身を普通の HTML として読み、中のタグの変数展開を、ほかの場所と同じように検査する。スクリプトが有効なブラウザは中身を生テキストとして読むが、エスケープした値は `<` を含まないので、データが `noscript` を閉じることはない。上の表の書き方をしなければ、どちらの読み方でも、データは、書ける位置（4.7.5）にだけ出る。

URL は、危険なスキームを挙げるのでなく、許すスキームを挙げる。`data:` の画像などを使うときは、`src="data:image/png;base64,{[ b64 ]}"` のように、スキームをテンプレートに書く。`script` の `src` と `base` の `href` は、データで場所を変えると、`https:` のままで別のスクリプトを読み込めるので、変数展開を書けない（Angular の Resource URL と同じ考え方）。

JS の属性と `script` 要素の中身には、変数展開を書けない。データを JavaScript の値として正しく埋め込む規則（JavaScript の文字列や式のエスケープ）は複雑で、誤りが脆弱性に直結する（Go の `html/template` の脆弱性の多くはここで起きた）。一方、テンプレートの作成者は、`script` 要素やイベントハンドラをテンプレートのテキストとして書ける。データは、`data-` 属性（`<button data-id="{[ id ]}">`）やテキストに入れ、スクリプトから `dataset` などで読めば、同じことができる。そこで、難しい規則を入れて許すことはしない。スクリプトが読んだデータをどう使うか（`innerHTML` に入れるなど）は、テンプレートの外の問題で、この節では防げない。

`style` 属性は、今のブラウザでは JavaScript を実行しないが、値で宣言を足したり（`; position: fixed`）、外部へ通信させたり（`url(...)`）できる。HTML のエスケープは、ブラウザが属性値を読むときに戻されるので、CSS の文字列の引用符も守れない。一方、`style` 属性に値を入れたい場面は多い。そこで、データが作れるのを、プロパティの値に使う文字だけに限る。CSS で値の外へ出たり、外部と通信したりするには、`;`、`:`、`(`、`/`、`\`、引用符、`@` のどれかが要り、どれも許す文字に入らない。プロパティ名はテンプレートに書く（`color: {[ c ]};`）。データにプロパティ名まで書かせると、ページを覆う表示（`position: fixed` など）も作れてしまう。`style` 要素の中身には、変数展開を書けない。

属性の分類は、Go の `html/template` に倣う。`data-` や名前空間の接頭辞を除いた名前でも比べ、名前に `src`、`uri`、`url` を含む独自の属性も URL として読むので、一覧にない属性の多くも安全側に倒れる。Go と違い、検査に落ちた値を無害な値に置き換えず、エラーにする。また、`script` と `style` の中身、引用符で囲まない属性値、`script` の `src` には、変数展開を書けない（Go はこれらを許し、脆弱性の多くはここで起きた）。

出力を読んだ側が、属性値やテキストを式として評価する場合（クライアント側のフレームワークの `x-on:click` や `{{ }}` など）は、この節では防げない。属性は、追加で禁止する属性やその接頭辞（`x-on:`、`hx-on` など）に指定すれば防げる。

##### 例（評価の結果）

どれも構文としては正しく、出力の文脈の解析か、評価の時点で決まる（構文の正例・誤例ではない）。

- 出力できる: `<a href="/items/{[ id ]}">`、`<img alt="{[ title ]}">`、`<textarea>{[ body ]}</textarea>`、`<a href="{[ url ]}">`（`url` が `https://...` のとき）
- 出力できる（続き）: `<div style="width: {[ pct ]}%">`
- 文脈エラー: `<a onclick="{[ code ]}">`、`<div {[ attrs ]}>`、`<input value={[ v ]}>`、`<{[ tag ]}>`、`<script>{[ v ]}</script>`、`<a href="{[ url ]}">`（`url` が `javascript:...` のとき）

## 5. 名前解決とスコープ (Scoping)

### 5.1 スコープルール

- スコープスタック: ルートコンテキストを底とし、`each`, `include` によってローカルスコープが積み上がる。
- 解決順序: 名前解決は「現在のローカルスコープ → 外側のローカルスコープ → ルート」の順序で行う。 <!-- rule: scope.lookup-order -->
- 未定義: 探索しても見つからない場合は実行時エラーとする。 <!-- rule: scope.walk -->

### 5.2 衝突回避とシャドーイング

- シャドーイング禁止: `each` の反復変数が、自身が属するスコープから見える外側の変数名を再定義（シャドーイング）することは禁止される。 <!-- rule: each.shadowing -->
- 例外: `include` の引数名は、呼び出し元の変数と重複してもよい（引数が優先される）。 <!-- rule: include.arg-shadow -->
- 識別子プレフィックス: `_`で始まる識別子は内部用に予約されており、変数名として使用すると構文エラーとなる。
- ルートキーとの衝突: `each` の反復変数名は、ルートJSONのトップレベルキーと同名であってはならない。

## 6. エラーハンドリング

処理は次の順序で行う。
最初に起きたエラーだけが通知され、複数のエラーが起きる入力でどれが通知されるかは、この順序で決まる。 <!-- rule: error.order -->

1. テンプレートのUTF-8の検査（2.0）、字句解析、構文解析（いずれも構文エラー）。
2. 出力の文脈の解析（4.7。文脈エラー）。
3. 入力データの検査（3.2。型エラー）。
4. 評価。パーシャルの読み込みと構文解析は、その `include` を評価する時点で行う。

以下の事象が発生した場合、即座に処理を中断し、エラーを呼び出し元へ通知する。 <!-- scope: intro -->

- 構文エラー: パース失敗、タグの閉じ忘れ、不正なトークン、予約語の使用、無効なUTF-8（2.0）など。 <!-- rule: lex.unclosed-tag -->
- 未定義参照: 存在しない変数（パス）へのアクセス。
- 型エラー: `each`の対象が配列でない、文字列化できない型（boolean, array, object）を出力しようとした、入力データが 3.2 の禁止される値を含む、など。
- Includeエラー: 対象ファイルが見つからない、`include_root`外へのアクセス、循環参照など。
- 衝突・シャドーイング違反: 禁止されたコンテキストでの変数名の重複。
- 文脈エラー: 出力の文脈（4.7）が許さない位置での変数展開（イベントハンドラの属性値、引用符で囲まない属性値、`script` 要素の中など。評価の前に決まる）と、許さないスキームになる URL の値（評価の時点で決まる）。

### 6.1 エラーの位置

エラーが位置を持つとき、位置は、テンプレートの行と列で表す。 <!-- scope: out -->
行は、LF（`\n`）で区切り、1 から数える。CRLF の CR は、それが終える行の最後の文字である。 <!-- scope: cont -->
列は、行の始まりからの文字（Unicode のスカラー値）の数に 1 を足したもので、バイトの数ではない。たとえば `日本語{[ if ]}` の `if` は、1 行 7 列である。 <!-- scope: cont -->
入力の終わりを指す位置は、入力の最後の文字の後ろである（最後の行の、最後の文字の列に 1 を足した列）。 <!-- scope: cont -->
エラーにどのトークンの位置を付けるかは、実装によってよい。 <!-- scope: cont -->
