# ミニテンプレート言語 Natsuzora v4.2 BNF（EBNF表記）

## 前提（文字コード）

入力テンプレートは UTF-8 のテキストである。無効な UTF-8（`spec.md` 2.0）は、字句解析の前に、構文エラーとして拒否する。

## 字句（トークン）規則

### (1) 予約記号（固定文字列）

```bnf
OPEN ::= "{["
CLOSE ::= "]}"
HASH ::= "#"
SLASH ::= "/"
EQUAL ::= "="
COMMA ::= ","   （現行の文法では使わない）
EXCLAIM ::= "!"
PERCENT ::= "%"
DASH ::= "-"
DOT ::= "."
QUESTION ::= "?"
LBRACE ::= "{"
```

### (2) キーワード

```bnf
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
```

注: これらのキーワードは識別子として使用できない（予約語）

### (3) 特殊キーワード（`!` の後に続く）

```bnf
KW_UNSECURE ::= "unsecure"
KW_INCLUDE ::= "include"
```

注: これらは `!` の直後でキーワードとして認識される。また、予約語でもあるため識別子としては使用不可。

### (4) 空白

```bnf
WS ::= (" " | "\t" | "\r" | "\n")+
```

### (5) 識別子

```bnf
IDENT_START ::= "A".."Z" | "a".."z"
IDENT_CONT ::= IDENT_START | "0".."9" | "_"
IDENT ::= IDENT_START IDENT_CONT*
```

注: `_` で始まる識別子は禁止（`_` は2文字目以降でのみ使用可能）

### (6) 変数パス（ドット区切り）

```bnf
PATH ::= IDENT ( DOT IDENT )*
```

### (6.1) 変数修飾子

```bnf
MODIFIER ::= QUESTION | EXCLAIM
```

注: 変数展開の PATH 末尾に付与可能（例: `name?`, `user.email!`）

### (7) include 名（論理名）

```bnf
NAME_SEGMENT ::= IDENT_START IDENT_CONT*
NAME ::= "/" NAME_SEGMENT ("/" NAME_SEGMENT)*
```

### 追加制約（構文外の検証）

NAME は以下を満たす必要がある（満たさない場合は構文エラーとして扱ってよい）

- "//" を含まない（連続スラッシュ禁止）
- "\" を含まない（バックスラッシュ禁止）
- ":" を含まない（Windows パス区切り禁止）
- 空でない（NAME自体が空を許さないが明記）

注: `NAME_SEGMENT` は `IDENT` から予約語の除外を外したもので、予約語（`if`、`include` など）もセグメントにできる。`.` や `..` は NAME_SEGMENT に含まれないため、文法上すでに禁止されている

### (8) テキスト

```bnf
TEXT ::= （OPEN を開始としない任意の文字列の最長一致）
```

注: 実装では通常「次の '{[' まで」を TEXT として切り出す

### (9) タグ開閉（空白制御対応）

```bnf
TAG_OPEN ::= OPEN DASH?
TAG_CLOSE ::= DASH? CLOSE
```

注:

- `{[` と `-` の間、および `-` と `]}` の間に空白は許可されない
- `{[-` と `#`/`!`/`/` の間にも空白は許可されない（`{[-#if`、`{[-!`、`{[-/if`）
- `{[-`: 直前の TEXT の末尾から行頭までの空白を削除（行が空白のみの場合）
- `-]}`: 直後の TEXT の先頭から行末までの空白と改行を削除（行が空白のみの場合）
- Lexer レベルで処理され、AST ノードとしては存在しない
- どのテキストに作用するか（タグやコメントをまたぐ場合）は `spec.md` 4.3.3 に従う
- 行に非空白文字が含まれる場合は何もしない

## 構文（文法）規則

### 2.1 ルート

```bnf
TEMPLATE ::= NODE*

NODE ::= TEXT
  | VAR_NODE
  | IF_BLOCK
  | UNLESS_BLOCK
  | EACH_BLOCK
  | UNSECURE_OUTPUT
  | INCLUDE_NODE
```

### 2.2 変数展開

```bnf
VAR_NODE ::= TAG_OPEN VAR TAG_CLOSE
VAR ::= WS? PATH MODIFIER? WS?
```

注:
- MODIFIER は省略可能
- `?` は nullable（null を空文字列として出力）
- `!` は required（空文字列もエラー、ただし数値 0 は許可）

### 2.3 if ブロック

```bnf
IF_BLOCK ::= IF_OPEN NODE* IF_ELSE_PART? IF_CLOSE
IF_OPEN ::= TAG_OPEN HASH WS? KW_IF WS+ EXPR WS? TAG_CLOSE
IF_CLOSE ::= TAG_OPEN SLASH WS? KW_IF WS? TAG_CLOSE
IF_ELSE_PART ::= ELSE_OPEN NODE*
ELSE_OPEN ::= TAG_OPEN HASH WS? KW_ELSE WS? TAG_CLOSE
```

### 2.4 unless ブロック

```bnf
UNLESS_BLOCK ::= UNLESS_OPEN NODE* UNLESS_CLOSE
UNLESS_OPEN ::= TAG_OPEN HASH WS? KW_UNLESS WS+ EXPR WS? TAG_CLOSE
UNLESS_CLOSE ::= TAG_OPEN SLASH WS? KW_UNLESS WS? TAG_CLOSE
```

### 2.5 each ブロック

```bnf
EACH_BLOCK ::= EACH_OPEN NODE* EACH_CLOSE
EACH_OPEN ::= TAG_OPEN HASH WS? KW_EACH WS+ EXPR WS+ KW_AS WS+ IDENT WS? TAG_CLOSE
EACH_CLOSE ::= TAG_OPEN SLASH WS? KW_EACH WS? TAG_CLOSE
```

### 2.6 unsecure 出力（エスケープなし変数展開）

```bnf
UNSECURE_OUTPUT ::= TAG_OPEN UNSECURE_EXPR TAG_CLOSE
UNSECURE_EXPR ::= EXCLAIM KW_UNSECURE WS+ PATH WS?
```

注:

- `!` と `unsecure` の間に空白は許可されない
- `unsecure` と PATH の間には1つ以上の空白が必要
- PATH の値をHTMLエスケープせずにそのまま出力する

### 2.7 include（パーシャル）

```bnf
INCLUDE_NODE ::= TAG_OPEN INCLUDE TAG_CLOSE
INCLUDE ::= EXCLAIM KW_INCLUDE WS+ NAME INCLUDE_ARGS? WS?

INCLUDE_ARGS ::= (WS+ INCLUDE_ARG)+
INCLUDE_ARG ::= IDENT WS? EQUAL WS? PATH
```

注:

- `!` と `include` の間に空白は許可されない
- `include` と NAME の間には1つ以上の空白が必要
- include 引数は「1つ以上の空白」で区切られる
- カンマ区切りは存在しない
- include の value は PATH のみ（リテラル、式、関数呼び出しは存在しない）

### 2.8 コメント

```bnf
COMMENT ::= TAG_OPEN PERCENT COMMENT_CONTENT TAG_CLOSE
COMMENT_CONTENT ::= （CLOSE を含まない任意の文字列）
```

注:

- コメントは Lexer レベルで完全にスキップされ、AST ノードとしては存在しない
- そのため NODE の選択肢には含まれない
- 複数行のコメントも可能
- COMMENT_CONTENT は字句解析されず生のまま読み飛ばされ、最初に出現する `]}` で終端する
- `]}` の直前の `-` は内容ではなく右 trim フラグとして解釈される（内容は `-` で終われない）
- `]}` が現れる前に入力が終了した場合は構文エラー（閉じられていないコメント）
- 空白制御（trim）との併用が可能: `{[-% ... ]}`, `{[% ... -]}`, `{[-% ... -]}`
- コメント自体は出力を生成しないが、trim によって周囲の空白・改行を制御できる

### 2.9 デリミタエスケープ

```bnf
DELIMITER_ESCAPE ::= OPEN LBRACE CLOSE
```

注:

- `{[{]}` は厳密に 5 文字で固定（空白の挿入は一切許容されない）
- 空白制御との併用は不可（`{[-{]}` や `{[{-]}` は存在しない）
- Lexer レベルで処理され、TEXT として `{[` を出力する
- AST ノードとしては存在しない（TEXT ノードに変換される）

### 2.10 式（現行では PATH のみ）

```bnf
EXPR ::= PATH
```

## 構文外（セマンティクスに属する）追加制約

### (1) ブロックの対応

- IF_OPEN は対応する IF_CLOSE で閉じなければならない <!-- rule: syntax.block-match -->
- UNLESS_OPEN は対応する UNLESS_CLOSE で閉じなければならない
- EACH_OPEN は対応する EACH_CLOSE で閉じなければならない
- ブロックはネスト可能
- 異なる種類で閉じるのはエラー（例: {[#if ...]} ... {[/each]}）

### (2) each の as 必須

- each は必ず「as IDENT」を伴う（BNFで強制済み） <!-- rule: syntax.each-as -->

### (3) include 引数の重複

- 同一 INCLUDE の中で IDENT（key）の重複は禁止（構文エラー。`spec.md` 4.6.2.1）

### (4) include 名 NAME の禁止パターン

- 「//」「\」「:」が含まれる場合はエラー（前述）
- 「.」「..」は IDENT に含まれないため文法上禁止

### (5) 予約語と IDENT の関係

- 次の語は識別子として使用不可: if, unless, else, each, as, in, of, unsecure, true, false, null, include（`spec.md` 2.2）
- これらは文脈に関わらず予約語として扱われる。変数名、each の反復変数名、include 引数名のいずれにも使えない。例外として、NAME のセグメント（`NAME_SEGMENT`）には予約語を使える。`_` で始まる名前は使えない
- `unsecure` と `include` は `!` の後でのみキーワードとして認識される

### (6) 閉じられていないタグ

- `{[` で始まったタグが `]}` で閉じられないまま入力が終わる場合（入力が `{[` や `{[-` で終わる場合を含む）は構文エラー

## 実装メモ（非規範）

- 実装の字句解析は、`!unsecure` と `!include` を `EXCLAIM` とキーワードに分けず、1 つのトークン（Rust の `BangUnsecure`、`BangInclude`、Ruby の `:BANG_UNSECURE`、`:BANG_INCLUDE`）として切り出す。修飾子の `!` は単独のトークン（`Exclamation`、`:EXCLAMATION`）である
- 字句解析では TEXT と `{[ ... ]}` のセクションを交互に切り出すと実装しやすい
- `{[ ... ]}` の先頭記号で分岐すると判定が容易:
  - '#' ならブロック開始
  - '/' ならブロック終了
  - '!' なら unsecure または include（続く文字列で判定）
  - '%' ならコメント（CLOSE までスキップ）
  - '-' なら空白制御（直前の空白を行頭まで削除）
  - '{' ならデリミタエスケープ（`{[` をリテラル出力）
  - それ以外は VAR
- '-]}' は空白制御（直後の空白を行末まで削除）
