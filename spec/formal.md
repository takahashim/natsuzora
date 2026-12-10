# Natsuzora 形式仕様（Lean 4）

バージョン: 0.2（段階 1〜3 まで実装済み）

## 目的

`spec/spec.md` の意味論を Lean 4 で定義し、実行できる形式仕様にする。
形式仕様には2つの役割を持たせる。

1. 仕様の性質（trim はテキストの順序を変えない、エスケープした文字列に生の `<` が残らない、など）を、入力の大きさに上限を置かずに証明する。
2. 定義を実行するワーカーをオラクル（正解判定器）として、Rust 実装と Ruby 実装の出力を突き合わせる。

差分テスト（`spec/difftest.md`）は、Ruby と Rust の実装同士を比べる。
どちらも同じ誤りをしていれば、差分テストでは見つからない。
形式仕様との照合は、実装と仕様を比べるので、この種の誤りも見つけられる。

## 位置づけ

当面は `spec/spec.md` を規範とし、Lean の定義はその写しとする。
対象は spec.md v4.2 である。
Lean の定義を書く過程で spec.md の曖昧な点が見つかったら、spec.md を先に改訂する（CLAUDE.md の原則どおり）。
すでに分かっている改訂点は「spec.md を先に改訂する点」に挙げる。
Lean の定義を規範に格上げするかどうかは、まだ決めていない（「まだ決めていないこと」）。

構文は `spec/bnf.md` の EBNF を規範とし、Lean では構文の文法を別に書かない。
Lean の構文解析器は、bnf.md の「構文（文法）規則」と1対1に対応させる。
bnf.md が文章で定めている部分は、規則と1対1にはできない。
`TEXT` と `COMMENT_CONTENT` の範囲、キーワードと `IDENT` の最長一致がこれに当たる。
この部分は spec.md の §2 と §4.5.4 に従って Lean の字句解析器が定義を持ち、全列挙で実装と照合して確かめる。
bnf.md は v4.2 に合わせて更新した。両者に差がないことは、Lean の定義と照合で確かめた。

## 用語

| 用語 | 意味 |
|------|------|
| 形式仕様 | `formal/` の Lean の定義。字句、構文解析、評価を全域関数で書く |
| Lean ワーカー | 形式仕様の定義をそのまま実行し、difftest のワーカープロトコルに答えるプロセス |
| ドライバ | `rust/crates/natsuzora-difftest`。ケースを Lean ワーカーと各実装に与え、結果を比べるプログラム |
| 照合 | 同じ入力を Lean ワーカーと実装（Rust、Ruby）に与え、比較規則で結果を比べること |
| 対象外 | 段階の途中で、形式仕様がまだ定義していない構文を含む入力 |
| 全列挙 | 少数の文字と長さ N 以下のテンプレートと、小さなデータを、すべて生成すること |

## 構成

```
formal/
  lakefile.lean
  lean-toolchain
  Natsuzora/
    Value.lean       値（§3）、真偽判定、文字列化
    Lexer.lean       字句と空白制御（§2、§4.3、§4.5.4）
    Parser.lean      構文解析（bnf.md）、ブロックの対応
    Eval.lean        評価、スコープ（§4.4〜§4.6、§5）、入口 `render`
    Error.lean       エラーの型（§6）
  Proofs/            性質の証明
  Worker/Main.lean   Lean ワーカー
  Enum/Main.lean     全列挙のケースを JSONL で書き出す
```

照合は difftest のドライバで行い、Ruby 側に別のハーネスを置かない。
比較規則の実装を1か所にするためである。

## 形式仕様の書き方

- **証明した定義をそのまま実行する。** 実行用に別の実装を用意しない。`partial def` や `implemented_by` で定義を差し替えると、照合の相手が仕様ではなくその差し替えになるからである。そのため、定義はすべて全域関数で書き、停止を示す。Lean の標準ライブラリは `String` や `Nat` の演算をランタイムの実装に差し替えているので、Lean のコンパイラとランタイムは信頼する。
- **include の停止は、循環の検出で示す。** 呼び出し中のパーシャルの集合（§4.6.3）が呼び出しごとに1つ増え、パーシャルの数を超えないことを減少量にする。
- **パーシャルは写像で受け取る。** 形式仕様はファイルシステムを持たず、パーシャルの名前から中身への写像を引数に取る。名前の分割と `_` の付与（§4.6.1）は、名前の文字列に対する操作として書く。シンボリックリンクと `include_root` の外へのアクセス（§4.6.4）は実装の責務として、形式仕様の対象外にする。
- **エラーは帰納型にする。** spec.md §6 の5分類（`ParseError`、`UndefinedVariable`、`TypeError`、`IncludeError`、`ShadowingError`）と1対1に対応させる。`ReservedWordError` は持たない。§6 は予約語の使用を構文エラーに含めており、予約語の使用と別の構文違反が重なる入力でどちらを返すかは、仕様から決まらないからである。
- **検査の順序を定義に書く。** エラーが複数ある入力でどれを返すかは、検査の順序で決まる。順序は「spec.md を先に改訂する点」のとおりとする。
- **整数の範囲。** Lean の `Int` には上限がないので、§3.1 の範囲（±(2^53−1)）の検査を定義に明示的に書く。範囲外の値の扱いは「spec.md を先に改訂する点」のとおりとする。
- **`partial` を使ってよいのは入出力の層だけ。** `Worker/Main.lean` の JSON から `Value` への変換（`decode`）は、入力の JSON の深さに上限がないので `partial` で書く。意味を定める定義（`Natsuzora/` の下）には使わない。字句解析の `lex` は、入力の長さ + 1 を燃料にして構造再帰にしている。燃料が足りることの証明は段階 6 で行う。
- **リソースの上限を持たない。** Ruby 実装には、ブロックと include の入れ子の深さ（1024）と出力の大きさ（50 MB）の上限がある。この上限は spec.md にも Rust 実装にもない。形式仕様は上限を定義せず、照合の入力はこの上限に届かない大きさにとどめる。

## spec.md を先に改訂する点

どれも両実装のいまの挙動であり、spec.md に書かれていないものである。
段階 3 の前に spec.md へ書き写す。

- **範囲外の整数と浮動小数点数（§3.1、§3.2）。** 範囲外の整数と、整数とみなせない浮動小数点数は `TypeError` とする。`3.0` のように整数とみなせる浮動小数点数は Integer として扱う。共有テスト（`tests/errors.json`、`tests/basic.json`）がこの挙動を固定している。
- **入力データの検査の範囲。** 検査は入力データの全体に対して行い、テンプレートが参照しない値も対象にする。
- **検査の順序（§6）。** テンプレートの構文解析、入力データの検査、評価の順に行う。パーシャルの読み込みと構文解析は、その include を評価する時点で行う。

## Lean ワーカー

difftest のワーカープロトコル（`spec/difftest.md` の「ワーカープロトコル（JSONL）」）に従い、応答を1種類足す。

- stdin から1行1リクエスト `{id, template, data, partials}` を読み、stdout に1行1レスポンス `{id, ok, output}` か `{id, ok: false, error}` を書く。
- `error` は、形式仕様のエラーの型の名前（5種類）である。
- 対象外の入力には `{id, unsupported: true}` を返す。
- 起動したまま、ケースを順に処理する。
- `partials` は一時ディレクトリに書き出さず、写像として形式仕様に渡す。
- ワーカー自体の異常終了は、difftest と同じくハーネスエラーとして扱う。

## ドライバ

いまのドライバは、生成器が作ったケースを Rust 実装（プロセス内）と Ruby ワーカーに与えて比べる。
これに次の2つを足す。

- **JSONL からケースを読む入口。** 全列挙と固定コーパスが使う。
- **Lean ワーカーとの比較。** 起動コマンドは環境変数 `NATSUZORA_DIFFTEST_LEAN_CMD` で渡す。未設定なら Lean ワーカーとは比べず、いまの差分テストと同じ動きをする。

Lean ワーカーが対象外と答えたケースは、比べずに飛ばし、飛ばした件数を報告する。
件数を報告するのは、すべてのケースを飛ばした実行を成功と見分けるためである。
段階 5 からは、対象外の応答をハーネスエラーとして扱う。

### 比較規則

比較規則は difftest のものを使い、エラーの正規名を1か所だけ読み替える。
実装が返した `ReservedWordError` は、`ParseError` とみなしてから Lean ワーカーの結果と比べる。
Rust と Ruby の間で `ReservedWordError` と `ParseError` を区別して比べるのは、これまでどおり差分テストが受け持つ。

両方成功なら出力を UTF-8 のバイト列で比べ、両方失敗ならエラーの正規名で比べる。
それ以外はすべて乖離とする。

Ruby と Rust の例外を正規名に写す対応表は、difftest.md のものをそのまま使う。
形式仕様のエラーの型は spec.md §6 から決まるので、Lean ワーカーの側に対応表は要らない。

トークン列や AST は比べない。
これらの形は実装の都合（Ruby 実装が使う lexer_kit のトークン名など）で決まっていて、比べると仕様が実装に引きずられる。
内部の性質は、照合ではなく Lean の証明で受け持つ。

## 入力の出どころ

| 出どころ | 内容 | 目的 |
|----------|------|------|
| 共有テスト `tests/*.json` | 人が書いた例 | Lean の定義が spec.md の例と一致することを、実装と照合する前に確かめる |
| 全列挙 | 少数の文字、長さ N 以下のテンプレート、小さなデータ | 範囲内の入力をすべて試す。字句の境界（`]]}`、`{[{]}` の直後、trim と改行の組み合わせ）を漏れなく突く |
| difftest の生成器 | 文法に沿ったランダムな大きめの入力、shrink 付き | 全列挙の範囲を超える入力を試す |
| 固定コーパス `tests/difftest-corpus/*.jsonl` | fuzz と過去の乖離から作ったケース | 回帰を防ぐ。コーパスができてから使う |

### 共有テスト

`tests/*.json` の各ケースを Lean ワーカーに送り、`expected` か `error` と比べる。
これは実装との照合ではなく、形式仕様そのものの確認である。
一致しないケースは、Lean の定義の誤りか spec.md の曖昧さかを判定し、後者なら spec.md を改訂する。

共有テストの `error` は difftest の正規名と違う名前を使っているので、次の表で読み替える。
テストのファイルは書き換えない。

| 共有テストの `error` | 形式仕様のエラー |
|----------------------|------------------|
| `SyntaxError`、`ParseError`、`ReservedWordError` | `ParseError` |
| `UndefinedVariable` | `UndefinedVariable` |
| `TypeError`、`NullValueError`、`EmptyStringError` | `TypeError` |
| `ShadowingError` | `ShadowingError` |
| `IncludeError` | `IncludeError` |

`IncludeError` を期待するケースは、段階 4 の前に、循環するケースとパーシャルが見つからないケースを `tests/include.json` に足した。

### 全列挙

`Enum/Main.lean` が、ケースを JSONL で書き出す。
ドライバはこの JSONL を読み、各ケースを Lean ワーカー、Rust 実装、Ruby ワーカーに与えて比べる。
生成器は3通りある。

```bash
cd formal && lake build worker enum
.lake/build/bin/enum 5 $'{[]}-% \na' > chars.jsonl     # 文字の列。字句と trim を突く
.lake/build/bin/enum frag 3 > frag.jsonl              # タグの断片の列。構文と評価を突く
.lake/build/bin/enum include 3 > include.jsonl       # include とパーシャルの組。循環と欠落を突く
cd ../rust
NATSUZORA_DIFFTEST_LEAN_CMD=formal/.lake/build/bin/worker \
  NATSUZORA_DIFFTEST_CASES=../chars.jsonl cargo test --release -p natsuzora-difftest --test lean_check
```

文字の列では、`{`、`[`、`]`、`}`、`-`、`%`、空白、改行、`a` を使った。
ほかに、`\r` とタブを加えた集合と、タグの形を作る `#`、`/`、`x`、`.`、`?`、`!` を加えた集合でも走らせた。
断片の列では、断片（タグ、trim つきのタグ、テキスト、コメント、エスケープ、構文の誤り）23 個と、型や null や空や未定義や反復変数との衝突を含む 6 つのデータを組み合わせる。
include の列では、include と each と if の断片 12 個を並べ、`/a` と `/b` の中身（なし、または本体 8 種）の 81 通りの組と、2 つのデータに対して書き出す。
ケースの数は文字や断片の種類の N 乗で増えるので、検査の種類ごとに使うものを分けて N を伸ばす。

文字の抽象化には限界がある。
選ばなかった文字（`\r`、タブ、Unicode の文字、キーワードの一部だけの文字列など）は、共有テストと difftest の生成器で補う。

### difftest の生成器

生成器が作ったケースも、全列挙と同じくドライバが Lean ワーカーと各実装に与えて比べる。
生成器は if や each を含むケースを作るので、Lean ワーカーが対象外と答えなくなる段階 5 から使う。

## 証明する性質

候補を挙げる。
どれをいつ証明するかは、段階ごとに決める。

- 字句：コメントは最初の `]}` で終わる（§4.5.4）。`{[{]}` は `{[` 1つに置き換わる（§2.3）。
- trim：消えるのは空白と改行1つだけで、残るテキストの順序は変わらない（§4.3）。
- エスケープ：エスケープの関数の結果に `<`、`>`、`"`、`'` は現れず、`&` は5つの文字参照（`&amp;`、`&lt;`、`&gt;`、`&quot;`、`&#39;`）の先頭としてだけ現れる（§4.4）。
- 真偽判定と文字列化：§3.3 と §3.4 の表と一致する。
- include：呼び出し中のパーシャルと同じ名前の include を評価すると、`IncludeError` になる（§4.6.3）。評価が必ず終わることは、評価を全域関数として定義できることから従う。

## 段階

1つの段階を1つの PR にする。
段階 1〜5 は実装した。段階 6 は一部を証明した。実行した範囲と見つかったことは「段階 1〜5 の結果」と「段階 6 の結果」に書く。

1. **ドライバの一般化**：JSONL からケースを読む入口と、外部のワーカーとの比較を足す。Lean ワーカーはまだないので、Ruby ワーカーを外部のワーカーとして使い、動作を確かめる。
2. **字句と trim**：テキスト、コメント、デリミタのエスケープ、trim を Lean で定義する。それ以外のタグを含む入力は対象外とする。共有テストは `comment.json` と `delimiter_escape.json` のうち、対象外にならないケースで確かめる。全列挙で Rust、Ruby と照合する。
3. **値と評価**：変数展開、if、unless、each、unsecure を足す。`whitespace_control.json` は16件中15件が変数を使うので、この段階で確かめる。全列挙に小さなデータを加える。
4. **include**：パーシャルの写像を足す。循環を含む小さなパーシャルのグラフを全列挙する。
5. **生成器による照合**：difftest の生成器が作ったケースを、Lean ワーカーとも比べる。この段階から、対象外の応答をハーネスエラーとして扱う。
6. **証明**：上の性質を証明する。段階 2〜4 の途中で、定義ができた部分から進めてもよい。

## 段階 1〜5 の結果

- **照合の範囲。** 共有テスト 313 件（段階 4 で include のケースを 36 件足した）が、対象外なしで Lean と一致した。全列挙は、文字の列の長さ 6 まで（約 60 万件）、`\r` とタブを加えた長さ 5（約 18 万件）、タグの形を作る文字の長さ 5（約 27 万件）、断片の列の長さ 4（約 175 万件）で、Rust、Ruby、Lean が全件一致した。
- **見つかった実装の誤り。** Rust と Ruby は、入力が `{[` や `{[-` で終わると、閉じていないタグを黙って受理していた。spec.md §6 は閉じ忘れを構文エラーとしているので、両実装を直し、`tests/errors.json` にケースを足した。タグの内側にトークンがある閉じ忘れは、もともと後段の構文解析で失敗していた。
- **trim の定義。** spec.md の手順は「直前のテキストノード」としか書いていなかった。両実装はテキストをタグで区切ったトークンの単位で動き、左 trim はコメントやほかのタグをまたいで最後のテキストに効き、右 trim はテキストが現れるまで持ち越される。Lean の定義はこの挙動を写し、spec.md §4.3.3 に書き足した。
- **include の定義。** パーシャルは、名前から中身への写像として受け取る。評価の順序は、循環の検査、パーシャルの読み込みと解析、引数の評価、本体の評価で、Rust と Ruby の実装がこの順に動いていたので、spec.md §4.6.2.1 に書いた。評価されない分岐の `include` は、パーシャルがなくても、構文エラーがあっても失敗しない。include の列の長さ 3（約 31 万件、結果は成功が約 3%、`IncludeError` が約 11%、そのほか 4 種のエラー）で、Rust、Ruby、Lean が全件一致した。
- **include 名の予約語。** `/true` や `/include` のように予約語を名前の区間に使う入力を、Rust と Ruby はどちらも受理していた（`/if` など 5 語は拒否）。bnf.md は名前を `IDENT`（予約語を除く）としていたので、いったん 7 語（`in`、`of`、`unsecure`、`true`、`false`、`null`、`include`）を構文エラーにした。のちに、`/layout/each` のような名前を使えるようにするため、`NAME` のセグメントだけは予約語でもよいと改めた（`NAME_SEGMENT`、spec.md §4.5.5、bnf.md (7)）。引数名と反復変数名は、これまでどおり予約語を使えない。
- **生成器による照合。** difftest の生成器（`tests/differential.rs` の `lean_agrees`）が作ったケースを、Rust、Ruby、Lean の三者で比べる。固定の乱数ではなく 10 万ケースを走らせ、全件一致した。対象外の応答は一致と数えず、失敗にする。
- **全列挙が拾いにくいもの。** 断片の列は、成功するケースが約 6% にとどまる。ブロックの対応が取れた入力は、生成器による照合（段階 5）で補った。

## 段階 6 の結果

`formal/Natsuzora/Proofs.lean` に、345 の定理を Lean で証明した。
`sorry` はなく、使う公理は `propext`、`Classical.choice`、`Quot.sound` だけである。
ライブラリのルート（`Natsuzora.lean`）が `Proofs` を読み込むので、`lake build` が証明を検査する。

証明のために、`trimLeading`、`trimTrailing` を文字のリストに対する関数（`trimLeadingL`、`trimTrailingL`）の上に書き直し、`escape` から1文字の分（`escapeChar`）を、`include` の1回の評価から `includeStep` を取り出し、`path` と `includeName` が使う `String.splitOn` と `List.span` を、文字のリストに対する `splitOnChar` と `takeWhile`、`dropWhile` に置き換えた。
挙動は変わらず、書き直したあとも、共有テスト 313 件と全列挙で Rust、Ruby と全件一致した。

### 定理が保証する範囲

定理には、性質の向きが違う2種類がある。

- **形の保証**：出力や削除部分が満たす条件を言う。何もしない関数でも満たせることがある。
- **対応の保証**：入力に対して、結果が一意に決まることを言う。実装を取り替える回帰は、こちらでないと検出できない。

trim とエスケープには両方を置いた。形の保証だけでは、`trim` を恒等関数にしても、`<` を `&gt;` に変えても定理が通るからである。

| 領域 | 形の保証 | 対応の保証 |
|------|----------|------------|
| 左 trim（§4.3.1） | 削るのは末尾のスペースとタブだけで、残りは順序を保つ（`trimTrailing_removes_only_hspace`） | 最後の行が空白だけなら、その行の空白をすべて削る（`trimTrailing_trims_blank_last_line`）。空白以外があれば何も削らない（`trimTrailing_keeps_nonblank_last_line`） |
| 右 trim（§4.3.2） | 削るのは先頭のスペースとタブと改行1つだけ（`trimLeading_removes_only_hspace_and_a_break`） | `\n`、`\r\n`（1組）、`\r` のそれぞれで、改行までを削る（`trimLeading_lf`、`_crlf`、`_cr`）。空白だけなら空になる（`_blank`）。空白以外が続けば何も削らない（`_keeps_nonblank`） |
| trim の適用範囲（§4.3.3） | | 左 trim はタグ（コメントを含む）をまたいで最後のテキストに効き（`modifyLastText_crosses_tag`）、右 trim の指定はタグをまたいで持ち越され、次のテキストに適用される（`strip_survives_tag`、`right_trim_reaches_next_text`） |
| エスケープ（§4.4） | 結果は文字参照と、特別な5文字以外の1文字の連なり（`escape_blocks`）。`<`、`>`、`"`、`'` は現れない（`escape_no_special`） | 5文字それぞれの変換先（`escapeChar_amp`、`_lt`、`_gt`、`_quot`、`_apos`）。ほかの文字はそのまま（`escapeChar_other`）。文字ごとに行われる（`escape_append`） |
| 変数展開（§4.4） | | 名前解決に失敗すれば、どの修飾子でもそのエラー（`var_resolve_error`）。文字列化に成功すれば、その結果に `escape` を適用して出力する（`var_escapes`）。文字列化に失敗すればそのエラー（`var_stringify_error`）。`unsecure` は適用しない（`unsecure_not_escaped`） |
| 修飾子の表（§4.4） | | `なし`、`?`、`!` と、`null`、空文字列、値ありの全9通り。`!` は空文字列を拒むが数値 0 は許す |
| 名前解決（§5.1） | | 内側のスコープは同名のルートより優先される（`lookup_scope_before_root`）。スコープが何段あっても、どれにも名前がなければルートを引く（`lookup_root_after_scopes`） |

次の性質も証明した。

- **真偽判定と文字列化（§3.3、§3.4）**：表のとおりに、各値の真偽と文字列化の結果を定理にした。
- **字句解析（§4.5.4、§2.3）**：タグは最初の `]}` で終わる（`scanTag_first_close`）。`]}` があれば `scanTag` は成功し、なければ `none` で構文エラーになる（`scanTag_none_iff`）。成功すると残りの入力は `]}` の分だけ短くなる（`scanTag_rest_shorter`）。燃料が入力の長さより大きければ、字句解析の結果は燃料によらない（`lex_fuel_stable`）。`{[{]}` はリテラルの `{[` になる（`lex_delimiter_escape`）。コメントは出力に何も足さない（`comment_adds_no_item`）。
- **検査の順序（§6）**：構文エラーは入力データの検査より先に報告される（`render_parse_error_first`）。構文解析が通れば、入力データが連想配列でない、または禁じられた値を含むなら、評価の結果によらず型エラーになる（`render_data_before_eval`）。
- **シャドーイング（§5.2）**：反復変数が見えている名前と重なると、配列が空でなければシャドーイングエラーになり（`each_shadowing`）、空ならエラーにならない（`each_empty`）。検査が反復ごとであることの証明にあたる。
- **if と unless（§4.5.1）**：真偽と `else` の有無の各場合で、評価される節を定理にした。
- **識別子（§2.2、§5.2）**：予約語と、`_` で始まる名前は識別子にならない。識別子は英字で始まる。
- **include（§4.6.3）**：呼び出し中の名前と同じ名前の `include` は `IncludeError` になる（`include_cycle`）。燃料は十分である。呼び出し中の名前の重ならないパーシャルの数が `remaining` で、呼び出しごとに真に減る（`remaining_lt`）。燃料が `remaining` より大きければ、評価の結果は燃料によらない（`renderLevel_fuel_stable`）。公開入口の `パーシャルの数 + 1` はこれを満たすので、燃料の上限のせいで本来成功する評価が `IncludeError` になることはない（`renderLevel_entry_fuel_sufficient`）。
- **各タグの形（§2.2〜§2.7）**：構文解析器 `parseTag` が受理するタグの内側の文字列は、`bnf.md` の規則を書いた `TagGram`（`Grammar.lean`）に合うものと、ちょうど一致する（`parseTag_iff`）。木の側の値（パス、修飾子、反復変数名、include の名前と引数）も一致する。`var`、`unsecure`、`if`、`else`、`unless`、`each`、`include` と各閉じタグを含み、`include` の引数名が重ならないことも文法の側に書いた。`TagGram` は構文解析器とは独立に書いてあるので、この定理の意味は `Grammar.lean` を `bnf.md` と見比べて読む人が保証する。
- **trim の全体（§4.3）**：`applyTrim` は、タグ（コメントを除く）をそのままの順序で残し、変えるのはテキストだけである（`applyTrim_tags`）。出力するテキストは、どれも、入力のテキストのどれかから、前後の空白だけを削ったものである（`applyTrim_texts`）。`spec.md` §4.3 の例（左 trim、右 trim、`\r\n`、コメントをまたぐ適用範囲、左 trim で空になったテキストが残ること、右 trim で空になったテキストが消えること）は、`TrimProofs.lean` の `example` で `applyTrim` 全体に固定した。
- **trim の独立した仕様（§4.3）**：trim の仕様を、実装（`applyTrim`、1 回の畳み込み）とは別の形で書き（`TrimSpec.lean`）、すべての入力で一致することを示した（`applyTrim_eq_trimSpec`）。仕様は、`spec.md` §4.3 の規則を、そのまま 2 つの走査に分けたもので、右 trim の走査は左から右へ（`-]}` の指定は、次のテキストまで持ち越される）、左 trim の走査は右から左へ（`{[-` は、その手前の、出力されるテキストの最後の 1 つに効く）進む。削る部分（先頭の空白と改行 1 つ、末尾の最後の行の空白）は、関数とは別の関係 `RightTrimSpec`、`LeftTrimSpec` で書き、関数と一致することを示した（`rightTrim_iff`、`leftTrim_iff`）。左 trim は冪等である（`trimTrailingL_idem`）。参照仕様の `Loads` が使う trim は、この仕様に置き換えても意味が変わらない（`loads_iff_trimSpec`）。これで、参照仕様は、trim について、実装に依存しない。
- **参照仕様の独立性（§3〜§6）**：評価の参照仕様は、実装の関数を使わない形にも書いてある（`Independent.lean` の `EvalI`、`RenderSpecI`）。名前解決、パスの探索、反復変数の重なり、include の引数の評価、パーシャルの探索、真偽判定、文字列化（`!`、`?` の表と `unsecure`）、HTML エスケープ、入力データの検査、タグ本体の両端の `-` の切り分けを、`spec.md` と `bnf.md` の規則を書いた関係（`PrimSpec.lean` の `ResolveSpec`、`WalkSpec`、`BindsSpec`、`ArgsSpec`、`Find`、`TruthySpec`、`StringifySpec`、`PlainSpec`、`EscapeSpec`、`RootOk`、`SplitSpec`）にして、それぞれ関数と同値であることを示した（`resolve_iff`、`walk_iff`、`binds_iff`、`args_iff`、`lookup_iff`、`truthy_iff`、`stringifyWith_iff`、`stringify_iff`、`escape_iff`、`validRoot_iff`、`splitTrim_iff`）。trim は `trimSpec`（`TrimSpec.lean`）で書く。`Eval` と `EvalI` は、すべての場合で同値で（`eval_iff`）、実装の `render` は `RenderSpecI` とちょうど一致する（`render_iff_I`）。これで、`EvalI` の側には、実装の関数が現れない。残る人手の確認は、`Grammar.lean`、`LexGrammar.lean`、`PrimSpec.lean`、`Semantics.lean`（`Independent.lean` の `EvalI` と同じ形）を、`spec.md` と `bnf.md` と見比べて読むことである。
- **任意のテキストの出力（§2.8、§2.9）**：有効な UTF-8 の文字列（Lean の `String`）は、どれでも、テンプレートの文字列 `literalSource s`（`{[` を `{[{]}` に直しただけのもの）に直せて、規則に合うルートの入力データなら、何を与えても、描画の結果は元の文字列と一致する（`literal_render`、`Literal.lean`）。空白、改行、`]}`、`{` や `[` の単独も、そのまま書ける。
- **無効な UTF-8（§2.0）**：UTF-8 の有効なバイト列は、文字（Unicode のスカラー値）の列を符号化したものである（`ValidUtf8`、`encodeScalar`、`Utf8.lean`）。RFC 3629 の表 3-7（先頭バイトと続きバイトの範囲）を書いた復号関数 `decodeUtf8` は、成功する入力が有効な列とちょうど一致し、結果が元の文字の列に戻る（`decodeUtf8_iff`、`decodeUtf8_none_iff`）。過長表現、サロゲート、`U+10FFFF` 超過、途中で切れた列、先頭にできないバイトは、例（`decide`）でも固定した。入力がバイト列のときの描画 `renderBytes`（`RenderBytes.lean`）は、テンプレートが無効なら、字句解析より先に、入力データやパーシャルが何であっても構文エラーを返し（`renderBytes_invalid`）、有効なら、復号した文字列を今までどおり描画する（`renderBytes_valid`）。有効な UTF-8 のバイト列で書いたテンプレートの描画でも、どの文字列もリテラルとして出力できる（`renderBytes_literal`）。パーシャルは `include` を評価する時点で検査し（評価されない分岐の `include` は、エラーにならない）、無効なら構文エラーである（`include_invalid_partial`）。モデルでは、無効なパーシャルを、字句解析に必ず失敗する本文（`{[`）に置き換えて、既存の規則に乗せた。共有テストの `invalid_utf8.json`（34 件、バイト列は16進）も、すべて定理にした。
- **段階をつなぐ性質（§6）**：入力が字句規則と文法に合う（`Accepts`）ことは、`tokenize` と `parse` が成功することと同値である（`accepts_iff`）。合わない入力は、データの検査より先に構文エラーになる（`render_rejects`）。合う入力でも、入力データが不正なら、評価の結果によらず型エラーになる（`render_data_checked`）。タグも `{[` もないテンプレートの出力は、そのテキストそのものである（`render_plain`）。
- **字句解析の全体（§2.8、§2.9、`bnf.md` の (8)、(9)）**：`tokenize` が成功する入力は、字句規則に合うトークン列（`WFToks`）を元の文字列に戻したもの（`unlex`）に限り、トークン列は文字列から一意に決まる（`tokenize_iff`）。字句規則は、テキストが空でないこと、`{[` はデリミタエスケープ `{[{]}` としてだけテキストに現れること、タグが最初の `]}` で終わること、タグの本文が `{` 1 文字だけならデリミタエスケープであってタグではないこと、テキストが 2 つ続かないこと（最長一致）である。これで、入力が `{[` で終わるなどの閉じ忘れが構文エラーになる理由（そのような入力に対応するトークン列がないこと）も、定理から読める。`WFToks` と `unlex` は `LexGrammar.lean` にあり、構文解析器の文法（`Grammar.lean`）と同じく、`bnf.md` と見比べて読む人が意味を保証する。
- **ブロックの対応（§2.1〜§2.5、追加制約の (1)）**：構文解析器 `parse` が受理する項目の列は、`bnf.md` の `TEMPLATE ::= NODE*` を書いた `Derives`（`Grammar.lean`）に合うものと、ちょうど一致し、返す節点の列がその導出になる（`parse_iff`）。`if`、`unless`、`each` が対応して閉じること、`else` が `if` の中に 1 つだけあること、閉じる種類が開く種類と一致すること、閉じていないブロックと対応のない閉じタグが拒否されることを含む。同じ項目の列に導出は 1 通りしかない（`Derives.unique`、文法は曖昧でない）。証明は、解析器のスタックの状態が読み終えた項目の何を表すかを不変条件（`Inv`）で定めて行った。
- **PATH と include 名（§4.2、§4.5.5）**：`path` は、識別子を `.` でつないだ列と、最長一致の残りに分ける。成功したときは、入力がその形に分かれ、残りの先頭は識別子の文字でも `.` でもない（`path_sound`）。逆に、そういう形の入力には必ず成功して、同じ識別子の列と残りを返す（`path_complete`）。`includeName` も、`NAME_SEGMENT` を `/` でつないだ名前に対して成功し（`includeName_complete`）、区間に `NAME_SEGMENT` でないもの（`_` で始まる名前、空）があれば失敗する（`includeName_rejects_bad_segment`）。予約語は、12 語のどれも区間にできる（`includeName_accepts_reserved`）。
- **評価の合成**：節点の列の評価は、前半と後半の評価の連結で、前半が失敗すれば後半は評価されない（`renderNodes_append`）。テキストだけの列は、そのテキストの連結になる（`renderNodes_texts`）。

### 証明が頼るもの

主要な定理（`formal/Natsuzora/Audit.lean` の 16 件）が依存する公理は、Lean 標準の `propext`、`Classical.choice`、`Quot.sound` だけである。証明には、`sorry`、`native_decide`、独自の `axiom` を使っていない。`check.sh` は、公理の一覧を調べ、`sorryAx` や `Lean.ofReduceBool` などが現れれば失敗する。参照仕様の側に残る関数は、文字や文字列の標準の定義（`Char`、`String`、`List`）と、各関数との同値を定理で示したもの（`isWs`、`isAlpha`、`isIdChar`、`reserved`）である。この上で信頼が残るのは、Lean のカーネルと、仕様を書いた関係（`Grammar.lean`、`LexGrammar.lean`、`PrimSpec.lean`、`Independent.lean`）が `spec.md`、`bnf.md` と合っているかを、人が読んで確かめることである。

### 証明していない性質

- Rust 実装と Ruby 実装についての、すべての入力についての性質。実装は証明の対象外で、Lean ワーカーとの照合（全列挙、生成器、共有テスト）が受け持つ。
- `lex` の出力が、入力のテキストとタグの連結に戻ること（字句解析の保存性）。

## `render` の例

共有テスト（`tests/*.json`）の全 313 件を、`render` についての定理として、Lean で示した
（`Natsuzora/Shared/*.lean`）。`render src data partials = 期待する出力かエラー` が、そのまま定理の
主張で、`gen_golden.rb --shared` が `tests/*.json` から書き出す。期待値を間違えれば、`rfl` か `decide` が失敗する。
13 ファイルの合計は約 40 秒で、1 ファイルあたり最大約 600 MB である。

`render ... = r` を、Lean に `rfl` で一度に計算させると、字句解析、構文解析、評価の計算が 1 つの等式の
中で絡み、ブロック、`each`、`include`、trim、コメントを含む例で重くなる。実測では、21 件のうち
9 件が、メモリを 1.5 GB 以上使って見張りに止められた。次の 4 つで、重さを避ける。

1. **3 段に分ける**：字句と構文（`frontEnd src = some nodes`）、入力データの検査（`decide`）、節点の評価
   （`renderLevel ... nodes = r`）を、それぞれ `rfl` と `decide` で示す（`RenderExamples.lean` の
   `render_stage`）。
2. **節点の列を値として書く**：`nodes` を Lean に計算させて埋めると、未評価の式のまま次の段に渡って、
   かえって重くなる。そこで、節点の列は、コンパイル済みの実行ファイル `front` が `frontEnd` を計算した値を
   書き込む。
3. **パーシャルも解析済みの値で与える**：`include` の評価の途中でパーシャルの字句解析を計算させると、
   パーシャルが長いほど計算が急に増える（18 文字で 1.4 GB 超。循環する `include` の例もこれが原因だった）。
   そこで、パーシャルを解析した結果（`frontErr`）を値として与える評価器 `renderLevelP` を用意し、元の評価器
   と等しいこと（`renderLevel_eq_P`）を一般の定理として一度だけ示した（`RenderParsed.lean` の
   `render_stageP`）。
4. **生成する**：例は、`gen_golden.rb` が `golden.json`（手で選んだ 21 件）と `tests/*.json`（共有テストの全件）
   から書き出す。例を足すときは、事例を足して、`check.sh` で `front` をビルドしてから、`ruby gen_golden.rb` と
   `ruby gen_golden.rb --shared` を実行する。生成ファイルは手で直さない。

`RenderExamples.lean` と `RenderInclude.lean` には、手で書いた例（3 段に分ける前の形、`include` の 1 回分の
規則 `includeStep_run` を使った循環の例）が残っている。

## 評価の参照仕様と、すべての入力についての性質

共有テストにない入力すべてについて示すために、評価の全体を、実装とは別の参照仕様に対応させた。

| 段階 | 内容 | 状況 |
|------|------|------|
| E1 | 評価の参照仕様を、`spec.md` §3〜§6 から、関係 `Eval`（節点、節点の列、`each` の反復）と `RenderSpec` として書く（`Semantics.lean`）。名前解決や引数の評価のような単純な部分には、既存の関数（`Env.resolve` など）を使う。 | 完了 |
| E2 | 実装の評価（`renderLevel`）と参照仕様が、両方向で一致する：`renderLevel_iff_eval`（`remaining ps stack < n` の下で `renderLevel ps n stack env nodes = r ↔ EvalNodes ps stack env nodes r`）。方向は、参照仕様から実装へ（`eval_impl`）と、実装から参照仕様へ（`spec_all`）。 | 完了 |
| E3 | `render` 全体：`render_iff`（`render src data ps = o ↔ RenderSpec src data ps o`）。字句、構文、評価の 3 つの一致の合成。 | 完了 |
| E4 | 参照仕様から導く、すべての入力についての性質（下）。 | 完了（下の一覧）。さらに足すことはできる |
| E5 | `spec.md` の各節と、定理、定義の対応表（下）。 | 完了 |

`Semantics.lean` は、`Grammar.lean`、`LexGrammar.lean` と同じく、`spec.md` と見比べて読む人が、意味を保証する。
相互帰納型ではなく、判断の種類（`Judge`）を持つ 1 つの帰納型 `Eval` にしたのは、相互帰納型に対する構造再帰が、
添字が構成子の引数でもあるために、カーネルの型検査を通らなかったからである。

### E4：すべての入力についての性質

- **決定性**：`render` の参照仕様は、同じ入力に、結果を 1 つしか持たない（`renderSpec_deterministic`）。節点の列の評価も決定的である（`evalNodes_deterministic`）。
- **全域性**：どの入力にも、参照仕様の結果がある（`renderSpec_total`）。
- **評価順（§6）**：先頭の節点がエラーになれば、残りが何であっても、そのエラーが結果になる（`eval_first_error`）。
- **エスケープの安全性（XSS 対策、§4.4、§4.5.3）**：`unsecure` を使わないテンプレートとパーシャルでは、出力に現れる `<`、`>`、`"`、`'` は、必ず、テンプレートかパーシャルのテキストに書かれたものである。データの値からは入らない（`xss_safe`）。`include` の先のパーシャルも対象で、読み込めるパーシャルのすべてが `unsecure` を含まないことを仮定する（`PartialsSafe`）。

- **合成（§6）**：節点の列の評価は、前半と後半の評価の合成である。前半がエラーなら、後半は評価されない（`evalNodes_append`）。テキストだけの列は、そのテキストの連結になる（`evalNodes_texts`）。
- **段階の分類（§6）**：構文エラーは、字句規則と文法に合わない入力か、評価の途中で読み込んだパーシャルの構文エラーのどちらかである（`render_parse_error_cases`）。入力データの不正は、構文が正しければ必ず型エラーになり、評価には進まない（`render_data_error`）。未定義参照、シャドーイング違反、Include エラーは、構文と入力データの検査を通ったあとの、評価でしか起きない（`render_eval_error`）。
- **`if` と `unless` の双対（§4.5.1）**：同じ値に対して、`if`（`else` なし）と `unless` は、本体の評価と空の出力を、入れ替えた形になる（`if_unless_dual`）。
- **`each` の反復の順序（§4.5.2）**：反復は左から右へ行われ、先頭の反復がエラーなら、残りは評価されない（`each_first_error`）。
- **スコープ（§5）**：節点の列の残りは、先頭の節点と同じ環境で評価されるので、先頭の節点が導入する束縛（反復変数、`include` の引数）は、残りから見えない（`evalNodes_cons_inv`）。`include` の引数は同名の変数に優先し、引数にない名前は、呼び出し元の環境のとおりに解決される（`include_arg_wins`、`include_caller_visible`）。

- **出力の出自（§4.4、§4.5.3）**：出力は、テンプレートかパーシャルのテキスト、データの文字列をエスケープしたもの、`unsecure` が出力するエスケープしないデータの文字列、の 3 種類の部品の連結である（`output_provenance`）。テキストの部品は、テンプレートかパーシャルに書かれたものに限り、エスケープしない部品は、`unsecure` がある場合に限る。`unsecure` を使わなければ、出力は、テキストの部品とエスケープした部品だけの連結で、データがそのまま入る部品は存在しない（`output_provenance_safe`）。

### E5：規則ごとの対応表

規則 1 つにつき 1 行で、`spec.md` の条項、Lean で読む箇所（定義かコンストラクタ。`ファイル:行`）、境界を示す共有テストを並べる。
この表を使うと、Lean の 4 つの文法・意味のファイル（`Grammar.lean`、`LexGrammar.lean`、`PrimSpec.lean`、`Independent.lean`）を通読しなくても、規則ごとに、仕様の文面、Lean の定義、境界の例を見比べられる。
表は `formal/gen_e5.rb` が書き出す。Lean の名前と共有テストの名前の実在を確かめ、行番号を求めて書き込み、なければ失敗する（CI は `--check` で、表が最新かを確かめる）。

<!-- e5:begin (formal/gen_e5.rb が書き出す。手で直さない) -->

#### 字句と空白制御

| 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|--------------|-----------|-----------------|----------------------|
| テキストは、そのまま出力する | §4.3 | `Independent.lean:68` EvalI.text | basic.json「plain text」 |
| `{[` は、デリミタエスケープ `{[{]}` としてだけテキストに現れる。テキストが 2 つ続かない（最長一致） | §2.3 | `LexGrammar.lean:49` WFToks<br>`LexGrammar.lean:18` encText<br>`LexProofs.lean:504` tokenize_iff | delimiter_escape.json「consecutive escapes」 |
| タグは最初の `]}` で終わる | §2.3 | `LexGrammar.lean:35` NoClose<br>`LexGrammar.lean:42` TokOk | comment.json「comment terminates at first close delimiter」 |
| 閉じていないタグは構文エラー | §6 | `LexProofs.lean:504` tokenize_iff | errors.json「unclosed tag open at end of input」 |
| タグ本体の先頭と末尾の `-` は、空白制御の指定 | §4.3 | `PrimSpec.lean:691` SplitSpec<br>`PrimSpec.lean:777` splitTrim_iff | whitespace_control.json「variable trim both」 |
| コメントは項目にならない | §4.5.4 | `TrimSpec.lean:163` isCommentInner<br>`TrimSpec.lean:171` leftRev | comment.json「comment is ignored」 |
| 左 trim：直前のテキストの、同じ行の末尾の空白を削る | §4.3.1 | `TrimSpec.lean:35` LeftTrimSpec<br>`TrimSpec.lean:171` leftRev | whitespace_control.json「variable trim before」<br>whitespace_control.json「variable left trim no-op when non-whitespace before tag」 |
| 右 trim：直後のテキストの、空白と改行 1 つを削る | §4.3.2 | `TrimSpec.lean:23` RightTrimSpec<br>`TrimSpec.lean:151` rightPass | whitespace_control.json「variable trim after」<br>whitespace_control.json「variable right trim no-op when non-whitespace on same line」 |
| 右 trim で空になったテキストは出力されず、あとの左 trim は、さらに手前のテキストに効く | §4.3.3 | `TrimSpec.lean:171` leftRev | whitespace_control.json「left trim skips a text emptied by a right trim」 |
| 左 trim で空になったテキストは出力されたままで、あとの左 trim は、そこで止まる | §4.3.3 | `TrimSpec.lean:171` leftRev | whitespace_control.json「left trim stops at a text emptied by a left trim」 |
| 実装の `applyTrim` は、独立した仕様 `trimSpec` と一致する | §4.3 | `TrimSpec.lean:291` applyTrim_eq_trimSpec | whitespace_control.json「if block trim all」 |

#### 入力の文字コード

| 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|--------------|-----------|-----------------|----------------------|
| 無効な UTF-8（過長表現、サロゲート、範囲外、途中で切れた列）のテンプレートは、構文エラー | §2.0 | `Utf8.lean:32` ValidUtf8<br>`Utf8.lean:336` decodeUtf8_iff<br>`RenderBytes.lean:32` renderBytes_invalid | invalid_utf8.json「invalid utf-8: overlong 3 bytes」 |
| 無効かどうかの検査は、字句解析より先に、全体に対して行う | §2.0 §6 | `RenderBytes.lean:32` renderBytes_invalid | invalid_utf8.json「invalid utf-8: invalid after valid syntax error」 |
| BOM は、ほかの文字と同じ 1 文字として残す | §2.0 | `Utf8.lean:336` decodeUtf8_iff | invalid_utf8.json「valid utf-8: BOM is kept as a character」 |
| 有効な UTF-8 なら、どの文字列も、リテラルとして出力できる | §2.3 §2.0 | `Literal.lean:43` literal_render<br>`RenderBytes.lean:46` renderBytes_literal | basic.json「emoji (4-byte UTF-8) in text body」 |

#### 構文

| 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|--------------|-----------|-----------------|----------------------|
| `{[` とタグ種別文字（`#` `/` `!` `%`）の間に、空白は置けない | §4.3.4 | `Grammar.lean:75` TagGram | block_errors.json「whitespace before hash」 |
| 識別子は `[A-Za-z][A-Za-z0-9_]*`。`_` で始まる識別子は使えない | §2.1 | `Grammar.lean:42` IsIdent<br>`PrimSpec.lean:27` IsAlphaChar | errors.json「identifier starting with underscore」 |
| 予約語は識別子にできない | §2.2 | `Grammar.lean:42` IsIdent<br>`PrimSpec.lean:42` reserved_eq | errors.json「reserved word if as variable」 |
| パスは、識別子を `.` でつないだもの（先頭や連続の `.` は不可） | §2.1 §4.4 | `Grammar.lean:46` PathGram | block_errors.json「double dot in path」<br>block_errors.json「path starting with dot」 |
| 修飾子は `?` か `!` のどちらか 1 つ | §4.4 | `Grammar.lean:52` ModGram | （共有テストなし） |
| `if` ブロックは `else` を 1 つまで持てる。`unless` は持てない。`else if` はない | §4.5.1 | `Grammar.lean:128` Derives | block_errors.json「else without if」 |
| ブロックの開きと閉じが対応する | §4.5 | `Grammar.lean:128` Derives<br>`ParseBlocks.lean:440` parse_iff | block_errors.json「if closed with /each」 |
| `each` は `as 名前` を必ず伴う | §4.5.2 | `Grammar.lean:75` TagGram | block_errors.json「each without as」 |

#### 変数展開と文字列化

| 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|--------------|-----------|-----------------|----------------------|
| 名前解決に失敗すれば、修飾子によらず、そのエラー | §4.4 | `Independent.lean:70` EvalI.var_unresolved | errors.json「undefined variable」 |
| 修飾子の表：`null` は `?` なら空、ほかは型エラー。空文字列は `!` なら型エラー | §4.4 | `PrimSpec.lean:184` StringifySpec | stringify.json「nullable modifier with null」<br>errors.json「required modifier with empty string」 |
| 整数は 10 進で出力する（負なら `-` が付く） | §3.4 | `PrimSpec.lean:115` DecInt<br>`PrimSpec.lean:147` decInt_toString | stringify.json「stringify min safe integer」 |
| 真偽値、配列、オブジェクトは、文字列化できない（型エラー） | §3.4 | `PrimSpec.lean:176` Unprintable | errors.json「stringify array」 |
| 出力は、`& < > " '` をエスケープする | §4.4 | `PrimSpec.lean:234` EscapeList<br>`PrimSpec.lean:244` EscapeSpec<br>`Independent.lean:72` EvalI.var_ok | basic.json「html escaping single quote」 |
| `unsecure` は、エスケープしないで出力する | §4.5.3 | `Independent.lean:78` EvalI.unsecure_ok<br>`PrimSpec.lean:504` PlainSpec | unsecure.json「unsecure outputs raw html」 |
| `unsecure` を使わなければ、データはエスケープされないまま出力に入らない | §4.4 §4.5.3 | `Independent.lean:270` xssI_safe<br>`Independent.lean:285` provenanceI_safe | unsecure.json「escaped and unsecure side by side」 |

#### 真偽判定と制御構文

| 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|--------------|-----------|-----------------|----------------------|
| 偽は `false`、`null`、`0`、`""`、`[]`、`{}`。それ以外（`"0"` を含む）は真 | §3.3 | `PrimSpec.lean:49` TruthySpec | truthiness.json「whitespace string is truthy」 |
| `if`：真なら then、偽なら else（なければ空） | §4.5.1 | `Independent.lean:84` EvalI.if_then<br>`Independent.lean:86` EvalI.if_else<br>`Independent.lean:88` EvalI.if_empty | if_block.json「if else - false branch」 |
| `unless`：偽のときだけ本体を評価する | §4.5.1 | `Independent.lean:92` EvalI.unless_skip<br>`Independent.lean:94` EvalI.unless_body | unless_block.json「unless zero shows body」 |
| `each` の対象は配列だけ（それ以外は型エラー） | §4.5.2 | `Independent.lean:98` EvalI.each_not_array | errors.json「each on non-array string」 |
| 反復は左から右へ行い、最初のエラーで止まる | §4.5.2 §6 | `Independent.lean:126` EvalI.each_cons_head_error<br>`Independent.lean:128` EvalI.each_cons_tail_error<br>`SemanticsProperties.lean:308` each_first_error | （共有テストなし） |
| 反復変数は、見えている名前（ルートのキーと外側のスコープ）と重なってはならない | §5.2 | `PrimSpec.lean:570` BindsSpec<br>`Independent.lean:122` EvalI.each_shadow | errors.json「shadowing error in each」 |

#### 名前解決と入力データ

| 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|--------------|-----------|-----------------|----------------------|
| 名前は、内側のスコープから外へ、最後にルートの順に探す | §5.1 | `PrimSpec.lean:404` LookupIn | edge_cases.json「each then access outer variable」 |
| パスをたどる：キーがなければ未定義参照、オブジェクトでない値の中は型エラー | §5.1 | `PrimSpec.lean:446` WalkSpec | errors.json「undefined nested path」<br>errors.json「access property on integer」 |
| 入力データは、ルートが連想配列で、浮動小数点数と範囲外の整数を含まない（参照されない値も対象） | §3.2 | `PrimSpec.lean:304` RootOk<br>`PrimSpec.lean:295` ValueOk | errors.json「fractional float not supported」<br>errors.json「out of range positive integer in if condition」 |
| `3.0` のような整数とみなせる値は、整数として扱う | §3.2 | `PrimSpec.lean:295` ValueOk | basic.json「whole number float treated as integer」 |

#### include

| 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|--------------|-----------|-----------------|----------------------|
| 同じ引数名を 2 回書くと、構文エラー | §4.6.2.1 `bnf.md` (3) | `Grammar.lean:75` TagGram<br>`Grammar.lean:69` ArgsGram | include.json「duplicate include arguments are a syntax error」 |
| `include` の名前は、`/` で始まり、名前セグメントを `/` でつないだもの | §2.1 §4.5.5 | `Grammar.lean:58` NameGram<br>`Grammar.lean:38` IsNameSeg | include.json「include name cannot end with a slash」<br>include.json「include name must start with a slash」 |
| 名前の各部分は、予約語でもよい。`_` 始まりにはできない | §2.2 §4.5.5 | `Grammar.lean:58` NameGram<br>`Grammar.lean:38` IsNameSeg<br>`Proofs.lean:993` includeName_accepts_reserved | include.json「include name segment may be the reserved word true」<br>include.json「include name segment cannot start with underscore」 |
| 引数名には、予約語を使えない | §2.2 | `Grammar.lean:63` ArgGram<br>`Grammar.lean:42` IsIdent | include.json「include argument name cannot be a reserved word」 |
| 呼び出し中の名前の `include` は、循環参照（Include エラー） | §4.6.3 | `Independent.lean:102` EvalI.include_cycle | include.json「self include is a cycle」 |
| パーシャルが見つからなければ、Include エラー | §4.6.1 | `Independent.lean:104` EvalI.include_missing | include.json「include of a missing partial is an include error」 |
| パーシャルの構文エラーは、その `include` を評価する時点で起きる | §4.6.2.1 §6 | `Independent.lean:106` EvalI.include_syntax | include.json「syntax error inside partial is a syntax error」<br>include.json「partial syntax error is reported only when evaluated」 |
| 無効な UTF-8 のパーシャルも、同じく、評価する時点の構文エラー | §2.0 §4.6.2.1 | `RenderBytes.lean:73` include_invalid_partial | invalid_utf8.json「invalid partial is a syntax error」<br>invalid_utf8.json「invalid partial in a branch that is not evaluated is not an error」 |
| 評価の順序：循環、パーシャルの読み込みと構文解析、引数、パーシャルの評価 | §4.6.2.1 | `Independent.lean:102` EvalI.include_cycle<br>`Independent.lean:104` EvalI.include_missing<br>`Independent.lean:106` EvalI.include_syntax<br>`Independent.lean:108` EvalI.include_args_error<br>`Independent.lean:110` EvalI.include_ok | include.json「missing partial is reported before an undefined argument」 |
| 引数は左から順に評価し、最初のエラーで止まる | §4.6.2.1 | `PrimSpec.lean:594` ArgsSpec | include.json「undefined argument value」 |
| 引数だけを束縛した新しいスコープで、パーシャルを評価する。呼び出し元の名前も、読み取りだけはできる | §4.6.2 | `Independent.lean:110` EvalI.include_ok<br>`SemanticsProperties.lean:345` include_arg_wins<br>`SemanticsProperties.lean:352` include_caller_visible | include.json「partial sees the each variable of the caller」 |
| ほかの `include` の引数は、パーシャルから見えない | §4.6.2 | `Independent.lean:110` EvalI.include_ok | include.json「partial cannot see the arguments of another include」 |
| 引数は、同名の変数があってもよい（シャドーイング禁止の例外） | §5.2 | `SemanticsProperties.lean:345` include_arg_wins | include.json「include allows shadowing」 |
| パーシャルの中の反復変数は、呼び出し元の反復変数や、引数と重なれない | §5.2 | `PrimSpec.lean:570` BindsSpec | include.json「each variable in a partial cannot shadow an argument」<br>include.json「each variable in a partial cannot shadow the caller's each variable」 |
| 評価されない分岐の `include` は、パーシャルがなくても、エラーにならない | §4.6.2.1 | `Independent.lean:110` EvalI.include_ok | include.json「partial is loaded only when evaluated」 |

#### エラーの順序

| 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|--------------|-----------|-----------------|----------------------|
| 構文、入力データの検査、評価の順。最初に起きたエラーだけを通知する | §6 | `Independent.lean:206` RenderSpecI<br>`Independent.lean:208` RenderSpecI.reject<br>`Independent.lean:209` RenderSpecI.bad_data | include.json「main template syntax error wins over an include error」<br>invalid_utf8.json「invalid utf-8 is reported before the data check」 |
| 節点の列の評価は、先頭の節点のエラーで止まる | §6 | `Independent.lean:116` EvalI.nodes_cons_head_error<br>`Independent.lean:118` EvalI.nodes_cons_tail_error<br>`SemanticsProperties.lean:34` eval_first_error | include.json「an error in the main template before the include wins」 |
| 実装の `render` は、独立した参照仕様と、すべての入力で一致する | §6 | `Independent.lean:241` render_iff_I | （共有テストなし） |

#### 対象外

- §4.6.1 ファイル解決、§4.6.4 セキュリティ（パストラバーサル）：ファイルシステムに関わるので、Lean の対象外。Rust と Ruby の共有テストと、difftest が確かめる。

<!-- e5:end -->

### 文書間の差

対応表を作るときに見つけた、文書間の差を記録する。

- 同じ引数名を 2 回書く `include`：`spec.md` 4.6.2.1 は構文エラーと定める。`bnf.md` の追加制約 (3) は「静的検証または実行時エラー」と書いていた。`spec.md`、Lean（`TagGram.include` の `Nodup`）、共有テスト（`include.json`「duplicate include arguments are a syntax error」）は、構文エラーで一致している。`bnf.md` の側を、構文エラーに直した。

## `spec.md` の例の検査

`spec.md` の例と表は、Lean の定理にして `check.sh` で検査する（`formal/gen_spec_examples.rb`）。

- 正例・誤例（`- 正:`、`- 誤:` の行と、§4.1 の表）は、`Accepts`（字句規則と文法に合う）か `¬ Accepts` の主張にする（`SpecAccepts.lean`）。
- §3.3、§3.4、§4.4 の表と §4.3 の例は、`spec.md` の ```ntzr-example の JSON 行（共有テストと同じ書式）にあり、`render` の定理にする（`SpecRender.lean`、`gen_golden.rb` が書き出す）。
- 例を書き換えたら `ruby gen_spec_examples.rb` を実行する。CI は、書き出した結果に差がないことを確かめる。

この検査で、`spec.md` §4.1 の表のブロック終了の例が `{[ /if ]}` だったこと（§4.3.4 と `tests/block_errors.json` は誤りとする形）を見つけ、`{[/if]}` に直した。§4.2 の `OPEN`、`CLOSE` は `bnf.md` と同じ `TAG_OPEN`、`TAG_CLOSE` に揃えた。

## 重い処理の見張り

macOS では、`ulimit -v` と `ulimit -d` が使えず（`setrlimit failed`）、Lean の `-M`（メモリ）と `-T`
（決定的な打ち切り）も、カーネルでの評価の暴走を止めない（実測：`-M 2048 -T 20000` を付けても 12 秒で
6.7 GB に達した）。そのため、`guard.sh` が、`lake build` などを動かしながら、0.5 秒ごとに Lean のプロセスの
メモリを調べ、2.5 GB（環境変数 `GUARD_MB` で変える。通常は約 700〜900 MB）を超えたら止める。
`check.sh` は、すべてのビルドを `guard.sh` の下で行う。暴走の速さは約 0.5 GB/秒なので、超過は 0.3 GB 程度で
収まる。止められた例は、上の 3 つのどれかで書き直す。

## CI

- Lean は elan で入れ、`formal/.lake` をキャッシュする（`.github/workflows/formal.yml`）。ビルドは `formal/check.sh` で行う。証明の検査は軽く（全体で約 15 秒、プロセス 1 つが約 900 MB）、`guard.sh` が Lean のメモリを見張る（「重い処理の見張り」）。重くなるのは、`render` の例を一度に `rfl` で評価させたときと、全列挙の照合（数十万〜数百万件）である。前者は、「`render` の例」の形で避ける。
- PR と push では、共有テストを Lean で確かめ、小さな N の全列挙で Rust、Ruby と照合する。証明は `lake build` が検査する。
- PR と push の照合には、生成器による 512 ケースも含める。大きな N の全列挙と、生成器による大量のケースは、夜間に回す（`.github/workflows/nightly.yml`、`formal/nightly.sh`）。毎日 03:17 JST に、6 つのケース（文字の列 6、CR とタブつき 5、タグの形の文字 5、断片 4、include 3、生成器 10 万件）を並列に走らせる。手動でも実行でき、縮小版（`SCALE=smoke`）で動作を確かめられる。乖離があれば、ログと proptest の回帰ファイルを artifact に保存し、issue を立てる。cargo-fuzz は含まない。まだ GitHub 上では一度も動かしていない。

## 決めたこと

- 形式仕様は Lean 4 で書く。fmspec は検討したが、再帰的な型（AST と値）と文字列の型がなく、検査も有界に限られるので採らない。
- 照合の相手は Rust 実装と Ruby 実装の両方とする。公開サイトを生成するのは Rust 実装なので、全列挙を Rust にも直接当てる。
- 照合は difftest のドライバで行う。相手はドライバの側で足し引きできるので、実装の数が変わっても形式仕様は変えずに済む。
- ワーカーのプロトコルと比較規則は difftest のものを使い、対象外の応答と `ReservedWordError` の読み替えだけを足す。
- エラーの型は spec.md §6 の5分類とする。
- 共有テストの `error` は表で読み替え、テストのファイルは書き換えない。
- 比べるのは出力とエラーの正規名だけで、トークン列や AST は比べない。
- Lean は v4.34.1 に固定し、外部ライブラリは使わず標準のものだけで書く（`formal/lean-toolchain`、`formal/lake-manifest.json`）。証明に必要な補題は、標準にないものを自分で証明した。
- 全列挙の文字の種類と長さの上限は、「全列挙」に書いた範囲とする。夜間の CI でそれより大きく回す（`nightly.sh`）。

## まだ決めていないこと

- Lean の定義を規範に格上げするか。格上げするなら、spec.md の文章と Lean の定義のどちらを先に直すかの手順も決める。

## 実行時の注意

Lean ワーカーが対象外と答える入力は、いまはない。

## 非目標

- エラーメッセージの文言と位置情報の一致。
- `ParseError` と `ReservedWordError` の区別。差分テストが受け持つ。
- シンボリックリンクとファイルシステムに関わる include の安全性（§4.6.4）。
- リソースの上限（入れ子の深さ、出力の大きさ）。実装の責務とする。
- Subaru（contract）の形式仕様。必要なら別に定義する。
