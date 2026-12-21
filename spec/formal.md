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

対象は spec.md v4.2 である。規範は、規則の範囲で分ける。

- **Lean が規範：** `spec.md`、`bnf.md` に `<!-- rule: ID -->` の印がある規則（E5 の表の規則 ID。メタの 3 件を除く）。この範囲では、`Natsuzora/Spec/` の定義が規範で、`spec.md` の文は、人が読むための正本である。両者がずれていれば、`spec.md` の文を直す。
- **`spec.md` が規範：** Lean の対象外（§4.6.1 ファイル解決、§4.6.4 セキュリティ、リソースの上限）と、設計意図、例、注。
- **実装との関係：** Rust と Ruby の実装は、どちらも、Lean の定義（ワーカー）と共有テストで確かめる。実装と Lean がずれたときは、実装を直す。Lean の側が誤りだと分かったら、下の手順で、Lean と `spec.md` を一緒に直す。

### 改訂の手順

規則を変えるときは、次の順に進める。

1. `spec.md`（か `bnf.md`）の文と、`Spec/` の規則（`Bnf.lean` の文法を含む）を、同じ PR で変える。規則 ID は、規則の意味が同じ間は変えない。規則を足すなら ID を足し、`spec.md` に印を付ける。
2. `tests/` に共有テストを足す。`spec.md` の例と表を変えたなら、`gen_spec_examples.rb` を実行する。
3. 生成物を更新する：`gen_golden.rb`、`gen_spec_examples.rb`、`gen_bnf.rb`、`gen_e5.rb`。
4. `check.sh`（証明、`Spec/` の検査）、`mutants.rb` の変異の追加（規則を足したとき）、`mutation.rb --check` を通す。
5. Rust と Ruby の実装を直して、テストを通す。

CI は、規則 ID の印の過不足（`gen_e5.rb`）、生成物の差（`gen_*.rb --check`）、`Spec/` の閉じ方（`check_spec.rb`）、変異の一覧（`mutation.rb --check`）、証明（`check.sh`）、Lean ワーカーと実装の照合を見る。

### 規範にするときの限界

次の 1 点は、機械で確かめていない。規範を Lean に置いても、残る。

- 段落の中の、文ごとの印。段落、箇条書き、表は、規則 ID か範囲の印（`scope: intro`、`scope: cont`、`scope: out`）を持たなければならない（`gen_e5.rb` が検査する）が、1 つの段落の中の文は、1 つの印でまとめて扱う。印のない文は、`spec.md` を規範とする。

文法の値と `Spec/` の一致は、`BnfValid ↔ Loads` として証明した（「文法の値と `bnf.md`」）。全列挙の照合（約 130 万件、乖離 0）も、あわせて行っている。

改訂点で見つかったことは、「`spec.md` を先に改訂する点」に挙げ、改訂のあとで、この節の手順に従う。

構文は `spec/bnf.md` の EBNF を規範とする。`bnf.md` の文法ブロックは、Lean の値（`Spec/Bnf.lean`）から書き出す
（「文法の値と `bnf.md`」）。Lean の構文解析器は、`bnf.md` の「構文（文法）規則」と1対1に対応させ、対応は証明している
（`Grammar.lean`、`LexGrammar.lean`）。`TEXT` と `COMMENT_CONTENT` の範囲、キーワードと `IDENT` の除外は、文法の演算子で書いてあり、
全列挙で実装と照合して確かめる。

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

読み方（層、読む順序、証明の書き方の約束、ファイルの早見表）は `formal/README.md` にある。
ここには中身の大まかな内訳だけを置く。

```
formal/
  README.md          コードの読み方
  lakefile.lean
  lean-toolchain
  Natsuzora.lean     入口（モジュールを読み込む順に並べたもの）
  Natsuzora/
    Spec/            規範の定義だけ（「参照仕様 `Spec/` と規則 ID」）
    Value.lean       値（§3）、真偽判定、文字列化
    Lexer.lean       字句と空白制御（§2、§4.3、§4.5.4）
    Parser.lean      構文解析（bnf.md）、ブロックの対応
    Eval.lean        評価、スコープ（§4.4〜§4.6、§5）、入口 `render`
    Error.lean       エラーの型（§6）
    *Proofs.lean など 証明（`Proofs`、`LexProofs`、`ParseTag`、`ParseBlocks`、
                       `TrimProofs`、`SemanticsProofs`、`BnfLang`、`BnfForward` など）
    Theorems.lean    主張だけの入口。`Audit.lean` が公理を調べる
    Contract/        Contract の実装と証明（`spec/contract-formal.md`）
  Worker/Main.lean   Lean ワーカー
  Enum/Main.lean     全列挙のケースを JSONL で書き出す
```

`Spec/` の定義が、規則の印のある範囲の規範であり（「位置づけ」）、実装の関数はそれと
一致することを証明する。証明に詳しくない人は、`Theorems.lean` の主張と `Spec/` の定義だけを
読めば、証明されている性質が分かる。

照合は difftest のドライバで行い、Ruby 側に別のハーネスを置かない。
比較規則の実装を1か所にするためである。

## 形式仕様の書き方

- **証明した定義をそのまま実行する。** 実行用に別の実装を用意しない。`partial def` や `implemented_by` で定義を差し替えると、照合の相手が仕様ではなくその差し替えになるからである。そのため、定義はすべて全域関数で書き、停止を示す。Lean の標準ライブラリは `String` や `Nat` の演算をランタイムの実装に差し替えているので、Lean のコンパイラとランタイムは信頼する。
- **include の停止は、循環の検出で示す。** 呼び出し中のパーシャルの集合（§4.6.3）が呼び出しごとに1つ増え、パーシャルの数を超えないことを減少量にする。
- **パーシャルは写像で受け取る。** 形式仕様はファイルシステムを持たず、パーシャルの名前から中身への写像を引数に取る。名前の分割と `_` の付与（§4.6.1）は、名前の文字列に対する操作として書く。シンボリックリンクと `include_root` の外へのアクセス（§4.6.4）は実装の責務として、形式仕様の対象外にする。
- **エラーは帰納型にする。** spec.md §6 の6分類（`ParseError`、`UndefinedVariable`、`TypeError`、`IncludeError`、`ShadowingError`、`ContextError`）と1対1に対応させる。`ReservedWordError` は持たない。§6 は予約語の使用を構文エラーに含めており、予約語の使用と別の構文違反が重なる入力でどちらを返すかは、仕様から決まらないからである。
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
| `ContextError` | `ContextError` |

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
- **trim の独立した仕様（§4.3）**：trim の仕様を、実装（`applyTrim`、1 回の畳み込み）とは別の形で書き（`TrimSpec.lean`）、すべての入力で一致することを示した（`applyTrim_eq_trimSpec`）。仕様は、`spec.md` §4.3 の規則を、そのまま 2 つの走査に分けたもので、右 trim の走査は左から右へ（`-]}` の指定は、次のテキストまで持ち越される）、左 trim の走査は右から左へ（`{[-` は、その手前の、出力されるテキストの最後の 1 つに効く）進む。削る部分（先頭の空白と改行 1 つ、末尾の最後の行の空白）は、関数とは別の関係 `RightTrimSpec`、`LeftTrimSpec` で書き、関数と一致することを示した（`rightTrim_iff`、`leftTrim_iff`）。左 trim は冪等である（`trimTrailingL_idem`）。参照仕様の `LoadsF` が使う trim は、この仕様に置き換えても意味が変わらない（`loads_iff_trimSpec`）。これで、参照仕様は、trim について、実装に依存しない。
- **参照仕様の独立性（§3〜§6）**：評価の参照仕様は、実装の関数を使わない形にも書いてある（`Spec/Eval.lean`、`Spec/Render.lean` の `Eval`、`RenderSpec`）。名前解決、パスの探索、反復変数の重なり、include の引数の評価、パーシャルの探索、真偽判定、文字列化（`!`、`?` の表と `unsecure`）、HTML エスケープ、入力データの検査、タグ本体の両端の `-` の切り分けを、`spec.md` と `bnf.md` の規則を書いた関係（`PrimSpec.lean` の `ResolveSpec`、`WalkSpec`、`BindsSpec`、`ArgsSpec`、`Find`、`TruthySpec`、`StringifySpec`、`PlainSpec`、`EscapeSpec`、`RootOk`、`SplitSpec`）にして、それぞれ関数と同値であることを示した（`resolve_iff`、`walk_iff`、`binds_iff`、`args_iff`、`lookup_iff`、`truthy_iff`、`stringifyWith_iff`、`stringify_iff`、`escape_iff`、`validRoot_iff`、`splitTrim_iff`）。trim は `trimSpec`（`TrimSpec.lean`）で書く。実装の関数を使う旧い形 `EvalF` と `Eval` は、すべての場合で同値で（`eval_iff`）、実装の `render` は `RenderSpec` とちょうど一致する（`render_iff_I`）。これで、`Eval` の側には、実装の関数が現れない。残る人手の確認は、`Grammar.lean`、`LexGrammar.lean`、`PrimSpec.lean`、`Semantics.lean`（`Spec/Eval.lean` の `Eval` と同じ形）を、`spec.md` と `bnf.md` と見比べて読むことである。
- **任意のテキストの出力（§2.8、§2.9）**：有効な UTF-8 の文字列（Lean の `String`）は、どれでも、テンプレートの文字列 `literalSource s`（`{[` を `{[{]}` に直しただけのもの）に直せて、規則に合うルートの入力データなら、何を与えても、描画の結果は元の文字列と一致する（`literal_render`、`Literal.lean`）。空白、改行、`]}`、`{` や `[` の単独も、そのまま書ける。
- **無効な UTF-8（§2.0）**：UTF-8 の有効なバイト列は、文字（Unicode のスカラー値）の列を符号化したものである（`ValidUtf8`、`encodeScalar`、`Utf8.lean`）。RFC 3629 の表 3-7（先頭バイトと続きバイトの範囲）を書いた復号関数 `decodeUtf8` は、成功する入力が有効な列とちょうど一致し、結果が元の文字の列に戻る（`decodeUtf8_iff`、`decodeUtf8_none_iff`）。過長表現、サロゲート、`U+10FFFF` 超過、途中で切れた列、先頭にできないバイトは、例（`decide`）でも固定した。入力がバイト列のときの描画 `renderBytes`（`RenderBytes.lean`）は、テンプレートが無効なら、字句解析より先に、入力データやパーシャルが何であっても構文エラーを返し（`renderBytes_invalid`）、有効なら、復号した文字列を今までどおり描画する（`renderBytes_valid`）。有効な UTF-8 のバイト列で書いたテンプレートの描画でも、どの文字列もリテラルとして出力できる（`renderBytes_literal`）。パーシャルは `include` を評価する時点で検査し（評価されない分岐の `include` は、エラーにならない）、無効なら構文エラーである（`include_invalid_partial`）。モデルでは、無効なパーシャルを、字句解析に必ず失敗する本文（`{[`）に置き換えて、既存の規則に乗せた。共有テストの `invalid_utf8.json`（34 件、バイト列は16進）も、すべて定理にした。
- **段階をつなぐ性質（§6）**：入力が字句規則と文法に合う（`Accepts`）ことは、`tokenize` と `parse` が成功することと同値である（`accepts_iff`）。合わない入力は、データの検査より先に構文エラーになる（`render_rejects`）。合う入力でも、入力データが不正なら、評価の結果によらず型エラーになる（`render_data_checked`）。タグも `{[` もないテンプレートの出力は、そのテキストそのものである（`render_plain`）。
- **字句解析の全体（§2.8、§2.9、`bnf.md` の (8)、(9)）**：`tokenize` が成功する入力は、字句規則に合うトークン列（`WFToksF`）を元の文字列に戻したもの（`unlex`）に限り、トークン列は文字列から一意に決まる（`tokenize_iff`）。字句規則は、テキストが空でないこと、`{[` はデリミタエスケープ `{[{]}` としてだけテキストに現れること、タグが最初の `]}` で終わること、タグの本文が `{` 1 文字だけならデリミタエスケープであってタグではないこと、テキストが 2 つ続かないこと（最長一致）である。これで、入力が `{[` で終わるなどの閉じ忘れが構文エラーになる理由（そのような入力に対応するトークン列がないこと）も、定理から読める。`WFToksF` と `unlex` は `LexGrammar.lean` にあり、構文解析器の文法（`Grammar.lean`）と同じく、`bnf.md` と見比べて読む人が意味を保証する。
- **ブロックの対応（§2.1〜§2.5、追加制約の (1)）**：構文解析器 `parse` が受理する項目の列は、`bnf.md` の `TEMPLATE ::= NODE*` を書いた `Derives`（`Grammar.lean`）に合うものと、ちょうど一致し、返す節点の列がその導出になる（`parse_iff`）。`if`、`unless`、`each` が対応して閉じること、`else` が `if` の中に 1 つだけあること、閉じる種類が開く種類と一致すること、閉じていないブロックと対応のない閉じタグが拒否されることを含む。同じ項目の列に導出は 1 通りしかない（`Derives.unique`、文法は曖昧でない）。証明は、解析器のスタックの状態が読み終えた項目の何を表すかを不変条件（`Inv`）で定めて行った。
- **PATH と include 名（§4.2、§4.5.5）**：`path` は、識別子を `.` でつないだ列と、最長一致の残りに分ける。成功したときは、入力がその形に分かれ、残りの先頭は識別子の文字でも `.` でもない（`path_sound`）。逆に、そういう形の入力には必ず成功して、同じ識別子の列と残りを返す（`path_complete`）。`includeName` も、`NAME_SEGMENT` を `/` でつないだ名前に対して成功し（`includeName_complete`）、区間に `NAME_SEGMENT` でないもの（`_` で始まる名前、空）があれば失敗する（`includeName_rejects_bad_segment`）。予約語は、12 語のどれも区間にできる（`includeName_accepts_reserved`）。
- **評価の合成**：節点の列の評価は、前半と後半の評価の連結で、前半が失敗すれば後半は評価されない（`renderNodes_append`）。テキストだけの列は、そのテキストの連結になる（`renderNodes_texts`）。

### 証明が頼るもの

主要な定理（`formal/Natsuzora/Audit.lean` の 16 件）が依存する公理は、Lean 標準の `propext`、`Classical.choice`、`Quot.sound` だけである。証明には、`sorry`、`native_decide`、独自の `axiom` を使っていない。`check.sh` は、公理の一覧を調べ、`sorryAx` や `Lean.ofReduceBool` などが現れれば失敗する。参照仕様の側に残る関数は、文字や文字列の標準の定義（`Char`、`String`、`List`）と、各関数との同値を定理で示したもの（`isWs`、`isAlpha`、`isIdChar`、`reserved`）である。この上で信頼が残るのは、Lean のカーネルと、仕様を書いた関係（`Grammar.lean`、`LexGrammar.lean`、`PrimSpec.lean`、`Independent.lean`）が `spec.md`、`bnf.md` と合っているかを、人が読んで確かめることである。

### 証明していない性質

- Rust 実装と Ruby 実装についての、すべての入力についての性質。実装は証明の対象外で、Lean ワーカーとの照合（全列挙、生成器、共有テスト）が受け持つ。

### 段階 5 の結果

変異 66 件（規則 56 件、変異のない規則 1 件）を、共有テストと `spec.md` の例 391 件で検査した。初回は 55 件が検出され、10 件が検出されず、1 件は等価として許した。

検出されなかった 10 件は、境界を固定する例が足りなかったもので、共有テストを足して検出された（Rust、Ruby、tree-sitter、Lean の全件が、足した例に合う）。
足した例は、`]}}` で終わるコメント、右 trim の `\r\n` と `\r`、左 trim のタブ、`else` が 2 つ、`each` の `as` の代わりの語、include の引数が呼び出し元の反復変数に優先すること、先頭に `/` のない include 名、include の引数が左から評価されること、参照されない浮動小数点数、構文エラーと不正な入力データが重なる入力である。
特に、浮動小数点数の変異は、参照される値が文字列化で型エラーになるので、参照されない値の例がなければ見えなかった。

許した 1 件は、`include.cycle`（循環の検出を外す）である。循環は、燃料（パーシャルの数 + 1）が尽きたときも `IncludeError` になるので、結果が変わらない。`include.args-private`（ほかの include の引数が見えない）は、見える状態が実装に存在せず、変異では破れない。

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
| E1 | 評価の参照仕様を、`spec.md` §3〜§6 から、関係 `EvalF`（節点、節点の列、`each` の反復）と `RenderSpecF` として書く（`Semantics.lean`）。名前解決や引数の評価のような単純な部分には、既存の関数（`Env.resolve` など）を使う。 | 完了 |
| E2 | 実装の評価（`renderLevel`）と参照仕様が、両方向で一致する：`renderLevel_iff_eval`（`remaining ps stack < n` の下で `renderLevel ps n stack env nodes = r ↔ EvalNodesF ps stack env nodes r`）。方向は、参照仕様から実装へ（`eval_impl`）と、実装から参照仕様へ（`spec_all`）。 | 完了 |
| E3 | `render` 全体：`render_iff`（`render src data ps = o ↔ RenderSpecF src data ps o`）。字句、構文、評価の 3 つの一致の合成。 | 完了 |
| E4 | 参照仕様から導く、すべての入力についての性質（下）。 | 完了（下の一覧）。さらに足すことはできる |
| E5 | `spec.md` の各節と、定理、定義の対応表（下）。 | 完了 |

`Semantics.lean` は、`Grammar.lean`、`LexGrammar.lean` と同じく、`spec.md` と見比べて読む人が、意味を保証する。
相互帰納型ではなく、判断の種類（`Judge`）を持つ 1 つの帰納型 `EvalF` にしたのは、相互帰納型に対する構造再帰が、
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

| ID | 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|----|--------------|-----------|-----------------|----------------------|
| `lex.text-verbatim` | テキストは、そのまま出力する | §4.3 | `Spec/Eval.lean:29` Eval.text | basic.json「plain text」 |
| `lex.delimiter-escape` | `{[` は、デリミタエスケープ `{[{]}` としてだけテキストに現れる。テキストが 2 つ続かない（最長一致） | §2.3 | `LexGrammar.lean:26` WFToksF<br>`Spec/Lex.lean:10` encText<br>`LexProofs.lean:509` tokenize_iff<br>`Spec/Lex.lean:54` WFToks<br>`Spec/Lex.lean:48` TokOk<br>`Spec/Lex.lean:24` unlex<br>`Spec/Lex.lean:20` unlexTok<br>`Spec/Lex.lean:16` tagBody | delimiter_escape.json「consecutive escapes」 |
| `lex.tag-end` | タグは最初の `]}` で終わる | §2.3 | `Spec/Lex.lean:27` NoClose<br>`LexGrammar.lean:19` TokOkF | comment.json「comment terminates at first close delimiter」 |
| `lex.unclosed-tag` | 閉じていないタグは構文エラー | §6 | `LexProofs.lean:509` tokenize_iff | errors.json「unclosed tag open at end of input」 |
| `trim.dash-flag` | タグ本体の先頭と末尾の `-` は、空白制御の指定 | §4.3 | `Spec/Lex.lean:44` SplitSpec<br>`PrimSpec.lean:616` splitTrim_iff<br>`Spec/Lex.lean:34` DashLeft<br>`Spec/Lex.lean:39` DashRight | whitespace_control.json「variable trim both」 |
| `lex.comment-skipped` | コメントは項目にならない | §4.5.4 | `TrimSpec.lean:134` isCommentInner<br>`TrimSpec.lean:142` leftRev<br>`Spec/Trim.lean:40` IsCommentTag | comment.json「comment is ignored」 |
| `trim.left` | 左 trim：直前のテキストの、同じ行の末尾の空白を削る | §4.3.1 | `Spec/Trim.lean:23` LeftTrimSpec<br>`TrimSpec.lean:142` leftRev | whitespace_control.json「variable trim before」<br>whitespace_control.json「variable left trim no-op when non-whitespace before tag」 |
| `trim.right` | 右 trim：直後のテキストの、空白と改行 1 つを削る | §4.3.2 | `Spec/Trim.lean:11` RightTrimSpec<br>`TrimSpec.lean:122` rightPass | whitespace_control.json「variable trim after」<br>whitespace_control.json「variable right trim no-op when non-whitespace on same line」 |
| `trim.right-empty` | 右 trim で空になったテキストは出力されず、あとの左 trim は、さらに手前のテキストに効く | §4.3.3 | `TrimSpec.lean:142` leftRev | whitespace_control.json「left trim skips a text emptied by a right trim」 |
| `trim.left-empty` | 左 trim で空になったテキストは出力されたままで、あとの左 trim は、そこで止まる | §4.3.3 | `TrimSpec.lean:142` leftRev | whitespace_control.json「left trim stops at a text emptied by a left trim」 |
| `trim.impl-eq-spec` | 実装の `applyTrim` は、独立した仕様 `trimSpec` と一致する | §4.3 | `TrimSpec.lean:262` applyTrim_eq_trimSpec<br>`Spec/Trim.lean:80` TrimRel<br>`Spec/Trim.lean:44` RightScan<br>`Spec/Trim.lean:64` LeftScan<br>`TrimSpec.lean:403` trimRel_iff | whitespace_control.json「if block trim all」 |

#### 入力の文字コード

| ID | 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|----|--------------|-----------|-----------------|----------------------|
| `utf8.invalid` | 無効な UTF-8（過長表現、サロゲート、範囲外、途中で切れた列）のテンプレートは、構文エラー | §2.0 | `Spec/Utf8.lean:18` ValidUtf8<br>`Utf8.lean:274` decodeUtf8_iff<br>`RenderBytes.lean:23` renderBytes_invalid<br>`Spec/Utf8.lean:6` encodeScalar<br>`Spec/Utf8.lean:13` encodeChars | invalid_utf8.json「invalid utf-8: overlong 3 bytes」 |
| `utf8.check-first` | 無効かどうかの検査は、字句解析より先に、全体に対して行う | §2.0 §6 | `RenderBytes.lean:23` renderBytes_invalid | invalid_utf8.json「invalid utf-8: invalid after valid syntax error」 |
| `utf8.bom` | BOM は、ほかの文字と同じ 1 文字として残す | §2.0 | `Utf8.lean:274` decodeUtf8_iff | invalid_utf8.json「valid utf-8: BOM is kept as a character」 |
| `utf8.literal-any-text` | 有効な UTF-8 なら、どの文字列も、リテラルとして出力できる | §2.3 §2.0 | `Literal.lean:47` literal_render<br>`RenderBytes.lean:37` renderBytes_literal | basic.json「emoji (4-byte UTF-8) in text body」 |

#### 構文

| ID | 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|----|--------------|-----------|-----------------|----------------------|
| `syntax.no-space-after-open` | `{[` とタグ種別文字（`#` `/` `!` `%`）の間に、空白は置けない | §4.3.4 | `Spec/Grammar.lean:57` TagGram<br>`Spec/Grammar.lean:14` IsWsOpt<br>`Spec/Grammar.lean:17` IsWsPlus | block_errors.json「whitespace before hash」 |
| `syntax.ident` | 識別子は `[A-Za-z][A-Za-z0-9_]*`。`_` で始まる識別子は使えない | §2.1 | `Spec/Grammar.lean:24` IsIdent<br>`Spec/Chars.lean:24` IsAlphaChar | errors.json「identifier starting with underscore」 |
| `syntax.reserved` | 予約語は識別子にできない | §2.2 | `Spec/Grammar.lean:24` IsIdent<br>`PrimSpec.lean:37` reserved_eq | errors.json「reserved word if as variable」 |
| `syntax.path` | パスは、識別子を `.` でつないだもの（先頭や連続の `.` は不可） | §2.1 §4.4 | `Spec/Grammar.lean:28` PathGram | block_errors.json「double dot in path」<br>block_errors.json「path starting with dot」 |
| `syntax.modifier` | 修飾子は `?` か `!` のどちらか 1 つ | §4.4 | `Spec/Grammar.lean:34` ModGram | （共有テストなし） |
| `syntax.if-else` | `if` ブロックは `else` を 1 つまで持てる。`unless` は持てない。`else if` はない | §4.5.1 | `ParseBlocks.lean:12` Derives | block_errors.json「else without if」 |
| `syntax.block-match` | ブロックの開きと閉じが対応する | §4.5 | `ParseBlocks.lean:12` Derives<br>`ParseBlocks.lean:440` parse_iff | block_errors.json「if closed with /each」 |
| `syntax.each-as` | `each` は `as 名前` を必ず伴う | §4.5.2 | `Spec/Grammar.lean:57` TagGram | block_errors.json「each without as」 |

#### 変数展開と文字列化

| ID | 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|----|--------------|-----------|-----------------|----------------------|
| `var.unresolved` | 名前解決に失敗すれば、修飾子によらず、そのエラー | §4.4 | `Spec/Eval.lean:31` Eval.var_unresolved<br>`Spec/Prim.lean:123` ResolveSpec | errors.json「undefined variable」 |
| `var.modifier-table` | 修飾子の表：`null` は `?` なら空、ほかは型エラー。空文字列は `!` なら型エラー | §4.4 | `Spec/Prim.lean:44` StringifySpec | stringify.json「nullable modifier with null」<br>errors.json「required modifier with empty string」 |
| `stringify.integer` | 整数は 10 進で出力する（負なら `-` が付く） | §3.4 | `Spec/Prim.lean:31` DecInt<br>`PrimSpec.lean:115` decInt_toString<br>`Spec/Prim.lean:25` DecNat | stringify.json「stringify min safe integer」 |
| `stringify.unprintable` | 真偽値、配列、オブジェクトは、文字列化できない（型エラー） | §3.4 | `Spec/Prim.lean:36` Unprintable<br>`Spec/Eval.lean:37` Eval.var_stringify_error | errors.json「stringify array」 |
| `escape.html` | 出力は、`& < > " '` をエスケープする | §4.4 | `Spec/Prim.lean:56` EscapeList<br>`Spec/Prim.lean:66` EscapeSpec<br>`Spec/Eval.lean:33` Eval.var_ok | basic.json「html escaping single quote」 |
| `unsecure.raw` | `unsecure` は、エスケープしないで出力する | §4.5.3 | `Spec/Eval.lean:41` Eval.unsecure_ok<br>`Spec/Prim.lean:116` PlainSpec<br>`Spec/Eval.lean:39` Eval.unsecure_unresolved<br>`Spec/Eval.lean:43` Eval.unsecure_stringify_error | unsecure.json「unsecure outputs raw html」 |
| `unsecure.no-raw-data` | `unsecure` を使わなければ、データはエスケープされないまま出力に入らない | §4.4 §4.5.3 | `Independent.lean:192` xssI_safe<br>`Independent.lean:207` provenanceI_safe | unsecure.json「escaped and unsecure side by side」 |

#### 出力の文脈

| ID | 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|----|--------------|-----------|-----------------|----------------------|
| `context.track` | 出力の文脈は、評価の前に、テンプレートのテキストだけを読んで決める。変数展開は文脈を変えない（URL の値の先頭を除く） | §4.7.1 | `Spec/Html.lean:62` Html<br>`Spec/Html.lean:357` analyzeNodes<br>`Spec/Html.lean:362` analyzeNode<br>`Spec/Html.lean:381` afterNode<br>`Spec/Eval.lean:79` Eval.nodes_cons_ok | context.json「after the tag ends」<br>context.json「after a comment」 |
| `context.branch` | `if` と `unless` は、各節の終わりの状態を合わせる | §4.7.1 | `Spec/Html.lean:362` analyzeNode | context.json「optional attribute」<br>context.json「branches in different places」<br>context.json「unless body opens a tag」 |
| `context.each` | `each` の本体は、前の状態と合わせた状態 S1 から読み、S1 に戻らなければならない | §4.7.1 | `Spec/Html.lean:385` eachEntry<br>`Spec/Eval.lean:63` Eval.each_items | context.json「each body in text」<br>context.json「each body not run」<br>context.json「each in a url」 |
| `context.static` | 文脈の誤りは、評価されない分岐でも、入力データの検査より先に、文脈エラー | §4.7.1 | `Proofs.lean:215` render_context_before_data | context.json「error in a branch not taken」<br>context.json「context before data」 |
| `context.states` | 状態の遷移（HTML の字句解析の簡略版） | §4.7.2 | `Spec/Html.lean:17` Quote<br>`Spec/Html.lean:46` TagPos<br>`Spec/Html.lean:252` htmlStep<br>`Spec/Html.lean:274` htmlFeed<br>`Spec/Html.lean:195` tagStep<br>`Spec/Html.lean:161` betweenStep<br>`Spec/Html.lean:241` commentStep<br>`Spec/Html.lean:94` isHtmlWs<br>`Spec/Html.lean:98` lowerAscii<br>`Spec/Html.lean:102` lowerName | context.json「bogus comment」<br>context.json「doctype then text」<br>context.json「less-than in text is not a tag」 |
| `context.raw-text` | `script` などの要素の中身は、終了タグまで生テキスト。`noscript` は生テキストにしない | §4.7.2 | `Spec/Html.lean:149` rawTags<br>`Spec/Html.lean:154` closeTag<br>`Spec/Html.lean:230` rawStep | context.json「after the script ends」<br>context.json「script content with upper-case tag」<br>context.json「noscript is not raw text: unquoted attribute」 |
| `context.join` | 2 つの状態は、同じなら合わせられ、同じ URL の値の中なら、データのあとに合わせる | §4.7.3 | `Spec/Html.lean:346` joinHtml | context.json「branch inside a url」<br>context.json「branch inside a url, both at the head」 |
| `context.url-prefix` | URL の値の先頭は、テンプレートのテキストの接頭辞を持ち、スキームが決まると確定する | §4.7.4 | `Spec/Html.lean:36` UrlPos<br>`Spec/Html.lean:175` urlStep<br>`Spec/Html.lean:167` isUrlTerm<br>`Spec/Html.lean:171` isTabOrNewline<br>`Spec/Html.lean:285` varNext<br>`Spec/Html.lean:31` kindTracks | context.json「scheme after the data」<br>context.json「character reference before the data」<br>context.json「url after a fixed prefix」 |
| `context.url` | 値の先頭に置いた変数展開は、許すスキームか相対 URL でなければ、文脈エラー | §4.7.4 | `Spec/Html.lean:299` urlOk<br>`Spec/Html.lean:290` schemeOk<br>`Spec/Html.lean:294` isUrlStop | context.json「javascript url」<br>context.json「javascript url with a tab」<br>context.json「relative url with a colon」<br>context.json「scheme prefix in the template」 |
| `context.var` | 変数展開は、テキスト、不正なコメント、生テキスト（`script`、`style` を除く）、引用符で囲んだ属性値でだけ書ける | §4.7.5 | `Spec/Html.lean:278` varPos<br>`Spec/Html.lean:342` varAllowed<br>`Spec/Html.lean:321` varOk<br>`Spec/Eval.lean:33` Eval.var_ok<br>`Spec/Eval.lean:35` Eval.var_context | context.json「text content」<br>context.json「html comment」<br>context.json「script element content」<br>context.json「event handler」 |
| `context.css` | `style` 属性の値の中の変数展開は、英数字、空白、`#` `%` `.` `,` `-` `_` 以外を含めば、文脈エラー | §4.7.5 | `Spec/Html.lean:317` cssOk<br>`Spec/Html.lean:313` cssChar | context.json「css value」<br>context.json「css declaration」<br>context.json「css function」<br>context.json「css colon」 |
| `context.in-tag` | タグの中の、引用符で囲んだ値の外には、変数展開を書けない | §4.7.5 | `Spec/Html.lean:278` varPos | context.json「unquoted attribute value」<br>context.json「inside a tag」<br>context.json「tag name」 |
| `context.unsecure` | `unsecure` は、テキストの状態でだけ書け、出力は検査しない | §4.7.6 | `Spec/Eval.lean:41` Eval.unsecure_ok | context.json「unsecure in text」<br>context.json「unsecure in an attribute」 |
| `context.include` | `include` は、テキストの状態でだけ書け、パーシャルはテキストの状態で始まり、テキストの状態で終わる | §4.7.6 | `Spec/Html.lean:389` partialOk<br>`Spec/Eval.lean:71` Eval.include_context | context.json「include in text」<br>context.json「include in an attribute」<br>context.json「partial that ends in a tag」 |
| `context.attr-kind` | 属性は、固定の規則で、JS、URL、`style`、普通に分ける | §4.7.7 | `Spec/Html.lean:23` AttrKind<br>`Spec/Html.lean:141` attrKind<br>`Spec/Html.lean:121` jsAttr<br>`Spec/Html.lean:129` urlAttr<br>`Spec/Html.lean:111` compareName<br>`Spec/Html.lean:106` hasInfix<br>`Spec/Html.lean:190` quoteChar | context.json「event handler, data- prefix」<br>context.json「data attribute as url」<br>context.json「custom url attribute」<br>context.json「xlink href」 |
| `context.policy` | 描画の API で、変数展開を書けない属性（名前と接頭辞）を足せる。分類は変えない | §4.7.7 | `Spec/Html.lean:85` Policy<br>`Spec/Html.lean:91` defaultPolicy<br>`Spec/Html.lean:329` extraForbidden<br>`Spec/Html.lean:117` inNames | context.json「forbid: framework prefix」<br>context.json「forbid: a url attribute keeps the rules for its text」<br>context.json「forbid: names are case-insensitive」 |
| `context.allow-data` | `data-` で始まる属性は、名前を挙げれば JS の属性として扱わず、残りの規則で分類する。`data-` で始まらない名前は効かず、禁止が優先する | §4.7.7 | `Spec/Html.lean:137` dataAllowed<br>`Spec/Html.lean:141` attrKind<br>`Spec/Html.lean:337` jsBlocked<br>`Spec/Html.lean:342` varAllowed | context.json「allow: data-to named」<br>context.json「allow: only the named attribute」<br>context.json「allow: onclick cannot be named」<br>context.json「allow: a forbidden attribute stays forbidden」<br>context.json「allow: a named data- attribute that is also a URL attribute keeps the URL rules」 |

#### 真偽判定と制御構文

| ID | 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|----|--------------|-----------|-----------------|----------------------|
| `truthy.table` | 偽は `false`、`null`、`0`、`""`、`[]`、`{}`。それ以外（`"0"` を含む）は真 | §3.3 | `Spec/Prim.lean:10` TruthySpec | truthiness.json「whitespace string is truthy」 |
| `if.branch` | `if`：真なら then、偽なら else（なければ空） | §4.5.1 | `Spec/Eval.lean:47` Eval.if_then<br>`Spec/Eval.lean:49` Eval.if_else<br>`Spec/Eval.lean:51` Eval.if_empty<br>`Spec/Eval.lean:45` Eval.if_unresolved | if_block.json「if else - false branch」 |
| `unless.body` | `unless`：偽のときだけ本体を評価する | §4.5.1 | `Spec/Eval.lean:55` Eval.unless_skip<br>`Spec/Eval.lean:57` Eval.unless_body<br>`Spec/Eval.lean:53` Eval.unless_unresolved | unless_block.json「unless zero shows body」 |
| `each.array-only` | `each` の対象は配列だけ（それ以外は型エラー） | §4.5.2 | `Spec/Eval.lean:61` Eval.each_not_array<br>`Spec/Eval.lean:59` Eval.each_unresolved<br>`Spec/Eval.lean:63` Eval.each_items | errors.json「each on non-array string」 |
| `each.order` | 反復は左から右へ行い、最初のエラーで止まる | §4.5.2 §6 | `Spec/Eval.lean:91` Eval.each_cons_head_error<br>`Spec/Eval.lean:93` Eval.each_cons_tail_error<br>`SemanticsProperties.lean:328` each_first_error<br>`Spec/Eval.lean:85` Eval.each_nil<br>`Spec/Eval.lean:89` Eval.each_cons_ok | （共有テストなし） |
| `each.shadowing` | 反復変数は、見えている名前（ルートのキーと外側のスコープ）と重なってはならない | §5.2 | `Spec/Prim.lean:131` BindsSpec<br>`Spec/Eval.lean:87` Eval.each_shadow | errors.json「shadowing error in each」 |

#### 名前解決と入力データ

| ID | 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|----|--------------|-----------|-----------------|----------------------|
| `scope.lookup-order` | 名前は、内側のスコープから外へ、最後にルートの順に探す | §5.1 | `Spec/Prim.lean:89` LookupIn<br>`Spec/Prim.lean:82` Find<br>`Spec/Prim.lean:100` LookupSpec | edge_cases.json「each then access outer variable」 |
| `scope.walk` | パスをたどる：キーがなければ未定義参照、オブジェクトでない値の中は型エラー | §5.1 | `Spec/Prim.lean:105` WalkSpec | errors.json「undefined nested path」<br>errors.json「access property on integer」 |
| `data.root-valid` | 入力データは、ルートが連想配列で、浮動小数点数と範囲外の整数を含まない（参照されない値も対象） | §3.2 | `Spec/Prim.lean:79` RootOk<br>`Spec/Prim.lean:70` ValueOk | errors.json「fractional float not supported」<br>errors.json「out of range positive integer in if condition」 |
| `data.types` | Integer、String、Boolean、Null、Array、Map の 6 種類。整数は ±(2^53−1) の範囲 | §3.1 | `Spec/Prim.lean:70` ValueOk | errors.json「out of range positive integer in if condition」 |
| `data.whole-float` | `3.0` のような整数とみなせる値は、整数として扱う | §3.2 | `Spec/Prim.lean:70` ValueOk | basic.json「whole number float treated as integer」 |

#### include

| ID | 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|----|--------------|-----------|-----------------|----------------------|
| `include.dup-args` | 同じ引数名を 2 回書くと、構文エラー | §4.6.2.1 `bnf.md` (3) | `Spec/Grammar.lean:57` TagGram<br>`Spec/Grammar.lean:51` ArgsGram | include.json「duplicate include arguments are a syntax error」 |
| `include.name` | `include` の名前は、`/` で始まり、名前セグメントを `/` でつないだもの | §2.1 §4.5.5 | `Spec/Grammar.lean:40` NameGram<br>`Spec/Grammar.lean:20` IsNameSeg | include.json「include name cannot end with a slash」<br>include.json「include name must start with a slash」 |
| `include.name-segment` | 名前の各部分は、予約語でもよい。`_` 始まりにはできない | §2.2 §4.5.5 | `Spec/Grammar.lean:40` NameGram<br>`Spec/Grammar.lean:20` IsNameSeg<br>`Proofs.lean:1027` includeName_accepts_reserved | include.json「include name segment may be the reserved word true」<br>include.json「include name segment cannot start with underscore」 |
| `include.arg-name` | 引数名には、予約語を使えない | §2.2 | `Spec/Grammar.lean:45` ArgGram<br>`Spec/Grammar.lean:24` IsIdent | include.json「include argument name cannot be a reserved word」 |
| `include.cycle` | 呼び出し中の名前の `include` は、循環参照（Include エラー） | §4.6.3 | `Spec/Eval.lean:65` Eval.include_cycle | include.json「self include is a cycle」 |
| `include.missing` | パーシャルが見つからなければ、Include エラー | §4.6.1 | `Spec/Eval.lean:67` Eval.include_missing | include.json「include of a missing partial is an include error」 |
| `include.syntax-at-eval` | パーシャルの構文エラーは、その `include` を評価する時点で起きる | §4.6.2.1 §6 | `Spec/Eval.lean:69` Eval.include_syntax | include.json「syntax error inside partial is a syntax error」<br>include.json「partial syntax error is reported only when evaluated」 |
| `include.invalid-utf8-partial` | 無効な UTF-8 のパーシャルも、同じく、評価する時点の構文エラー | §2.0 §4.6.2.1 | `RenderBytes.lean:65` include_invalid_partial<br>`Spec/Render.lean:44` RenderBytesSpec<br>`Spec/Render.lean:30` PartialSource<br>`Spec/Render.lean:35` PartialsSource | invalid_utf8.json「invalid partial is a syntax error」<br>invalid_utf8.json「invalid partial in a branch that is not evaluated is not an error」 |
| `include.eval-order` | 評価の順序：循環、パーシャルの読み込みと構文解析、引数、パーシャルの評価 | §4.6.2.1 | `Spec/Eval.lean:65` Eval.include_cycle<br>`Spec/Eval.lean:67` Eval.include_missing<br>`Spec/Eval.lean:69` Eval.include_syntax<br>`Spec/Eval.lean:73` Eval.include_args_error<br>`Spec/Eval.lean:75` Eval.include_ok | include.json「missing partial is reported before an undefined argument」 |
| `include.args-order` | 引数は左から順に評価し、最初のエラーで止まる | §4.6.2.1 | `Spec/Prim.lean:137` ArgsSpec | include.json「undefined argument value」 |
| `include.scope` | 引数だけを束縛した新しいスコープで、パーシャルを評価する。呼び出し元の名前も、読み取りだけはできる | §4.6.2 | `Spec/Eval.lean:75` Eval.include_ok<br>`SemanticsProperties.lean:366` include_arg_wins<br>`SemanticsProperties.lean:373` include_caller_visible | include.json「partial sees the each variable of the caller」 |
| `include.args-private` | ほかの `include` の引数は、パーシャルから見えない | §4.6.2 | `Spec/Eval.lean:75` Eval.include_ok | include.json「partial cannot see the arguments of another include」 |
| `include.arg-shadow` | 引数は、同名の変数があってもよい（シャドーイング禁止の例外） | §5.2 | `SemanticsProperties.lean:366` include_arg_wins | include.json「include allows shadowing」 |
| `include.each-shadow` | パーシャルの中の反復変数は、呼び出し元の反復変数や、引数と重なれない | §5.2 | `Spec/Prim.lean:131` BindsSpec | include.json「each variable in a partial cannot shadow an argument」<br>include.json「each variable in a partial cannot shadow the caller's each variable」 |
| `include.lazy` | 評価されない分岐の `include` は、パーシャルがなくても、エラーにならない | §4.6.2.1 | `Spec/Eval.lean:75` Eval.include_ok | include.json「partial is loaded only when evaluated」 |

#### 文法（`bnf.md`）

| ID | 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|----|--------------|-----------|-----------------|----------------------|
| `meta.bnf-grammar` | `bnf.md` の文法ブロックは、Lean の値 `rules` から `gen_bnf.rb` が書き出す。値の意味は `Matches`。実装の構文判定との照合は `check_bnf.rb`（全列挙） | `bnf.md` | `Spec/Bnf.lean:22` Ex<br>`Spec/Bnf.lean:37` Rule<br>`Spec/Bnf.lean:50` rules<br>`Spec/Bnf.lean:120` constraints<br>`Spec/Bnf.lean:125` lookup<br>`Spec/Bnf.lean:129` words<br>`Spec/Bnf.lean:143` Matches<br>`Spec/Bnf.lean:166` BnfAccepts<br>`Spec/Bnf.lean:182` BnfValid<br>`Spec/Bnf.lean:175` ArgsDistinct<br>`Spec/Bnf.lean:170` IncludeShape<br>`BnfDocProofs.lean:553` bnf_of_loads<br>`BnfForward.lean:646` bnf_forward<br>`BnfForward.lean:782` bnf_iff_shape<br>`BnfForward.lean:1093` loads_of_bnf<br>`BnfForward.lean:1078` loads_argsDistinct<br>`BnfForward.lean:1100` bnf_valid_iff | （共有テストなし） |

#### エラーの順序

| ID | 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |
|----|--------------|-----------|-----------------|----------------------|
| `error.order` | 構文、入力データの検査、評価の順。最初に起きたエラーだけを通知する | §6 | `Spec/Render.lean:15` RenderSpec<br>`Spec/Render.lean:17` RenderSpec.reject<br>`Spec/Render.lean:20` RenderSpec.bad_data | include.json「main template syntax error wins over an include error」<br>invalid_utf8.json「invalid utf-8 is reported before the data check」 |
| `error.node-order` | 節点の列の評価は、先頭の節点のエラーで止まる | §6 | `Spec/Eval.lean:81` Eval.nodes_cons_head_error<br>`Spec/Eval.lean:83` Eval.nodes_cons_tail_error<br>`SemanticsProperties.lean:36` eval_first_error<br>`Spec/Eval.lean:77` Eval.nodes_nil<br>`Spec/Eval.lean:79` Eval.nodes_cons_ok | include.json「an error in the main template before the include wins」 |
| `meta.render-eq-spec` | 実装の `render` は、独立した参照仕様と、すべての入力で一致する | §6 | `Independent.lean:163` render_iff_I<br>`Spec/Eval.lean:13` Judge<br>`Spec/Eval.lean:21` Loads<br>`Spec/Render.lean:9` toOutcome | （共有テストなし） |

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

## 参照仕様 `Spec/` と規則 ID

人が `spec.md`、`bnf.md` と見比べて読む Lean の範囲は、`Natsuzora/Spec/` に集めた。

```
Natsuzora/Spec/
  Types.lean    値、エラー、トークン、項目、節点、環境などの型
  Chars.lean    空白、英字、識別子の文字、予約語
  Utf8.lean     1 文字の符号化、有効な UTF-8
  Lex.lean      字句規則（トークン列を文字列に戻す unlex、WFToks、タグ本体の `-` の切り分け）
  Trim.lean     空白制御：削る部分と、2 つの走査（TrimRel）
  Grammar.lean  bnf.md の構文規則（TagGram、Derives）
  Prim.lean     真偽判定、文字列化、エスケープ、入力データの検査、名前解決、引数
  Eval.lean     評価の関係（Eval）
  Render.lean   render の関係（RenderSpec）と、バイト列の入口（RenderBytesSpec）
Natsuzora/Theorems.lean   実装との一致と、主な性質の主張
Natsuzora/ContextSim.lean    解析が決めた文脈と実際の出力の対応の基本の補題（1 文字ごとの対応、エスケープしたデータ）
Natsuzora/ContextUrl.lean    URL の検査の健全性（ブラウザが取り出すスキーム）の証明
Natsuzora/ContextValue.lean  出力の URL 属性の値（集めた値と解析の状態の対応）の証明
Natsuzora/ContextStatements.lean 出力の文脈の主張（render_output_safe）に使う定義と、その証明
Natsuzora/ContextTrace.lean  評価のトレース（EvalSegs、RenderSegs）と、どのトレースについても成り立つ安全性の証明
```

- `Spec/` は、定義だけを置く。定理も、実装の関数も使わず、import は `Natsuzora.Spec.*` だけである（`check_spec.rb` が検査し、`check.sh` が実行する。`Spec/` は単独でビルドできる）。
- 実装（`Lexer.lean`、`Parser.lean`、`Eval.lean` など）と証明は `Spec/` を import する。逆向きの import はない。
- `Spec/` の `Eval`、`Loads`、`RenderSpec`、`WFToks`、`TokOk` が、実装の関数を使わない形の正本である。実装の関数を使う旧い形は、証明の途中で使うために `F` を付けて残してある（`EvalF`、`LoadsF`、`RenderSpecF`、`WFToksF`、`TokOkF`）。`eval_iff` などで正本と同値である。
- `Theorems.lean` が、実装の `render`、`renderBytes`、`tokenize`、`applyTrim`、`parse` と、`Spec/` の関係の一致（`render_correct`、`render_bytes_correct`、`tokenize_correct`、`trim_correct`、`parse_correct`）と、決定性、全域性、エスケープの安全性、出力の出自、リテラルの出力、出力の文脈（§4.7）の性質を、主張として並べる。出力の文脈の性質は、評価のトレース `RenderSegs` の上で述べる。トレースは、`Eval` の成功する規則と 1 対 1 に対応する関係 `EvalSegs` で、テキストの節点をテキストの部品に、変数展開の値（文字列化してエスケープする前）をエスケープした部品に、`unsecure` の値をそのままの部品にする。トレースの部品の連結は `render` の出力で（`render_trace_sound`）、`render` が成功すればトレースがある（`render_trace_exists`）。安全性は、どのトレースについても成り立つ（`render_trace_safe`）ので、出力の全体を 1 つのテキストの部品と見なすような、評価に由来しない分け方では満たせない。主な定理は、`render_output_safe`（`render` が成功したときのトレースについて、同じことを述べる。データが入る位置とその属性の分類 `attrKind P`、URL の属性の値のスキーム、`style` 属性の値に入るデータ。JS の属性は `jsAttr`、追加で禁止した属性は `extraForbidden`、URL の属性の値は、出力を読んで集めたテキストとデータの列 `urlRuns` として、`url_scheme_sound` と同じ `flat`、`leadText` で述べる）、その URL の部分を検査だけについて述べる `url_scheme_sound`、文脈エラーがデータによらない `render_context_data_independent` である。証明の部品は `ContextSim.lean`、`ContextUrl.lean`、`ContextValue.lean`、`ContextStatements.lean`、`ContextTrace.lean` にある。これらの定理が保証しないこと（`unsecure` を使うテンプレート、出力の読み方とブラウザの字句解析の一致、文字参照を戻すこと、テンプレートが自分で書いたスキーム）は、`Theorems.lean` の節の冒頭に書いたを、主張として並べる。`Audit.lean` が、これらの公理を調べる。
- 空白制御の仕様（`TrimRel`）は、削る部分の関係（`RightTrimSpec`、`LeftTrimSpec`）と 2 つの走査の関係（`RightScan`、`LeftScan`）で書く。実装の関数 `trimSpec` との一致は `trimRel_iff`。
- `Outcome` は `unsupported` を持たない。ワーカーが「対象外」と答える入力は、もうない。

### 規則 ID

`spec.md` と `bnf.md` の規範文には、末尾に `<!-- rule: ID -->` を付ける。ID は E5 の表（下）の規則と同じで、節番号が動いても変わらない。
`gen_e5.rb`（CI は `--check`）は、次を検査し、崩れていれば失敗する。

- 表の規則 ID（メタの 2 件を除く）が、`spec.md` か `bnf.md` に 1 か所だけ印を持つ。表にない印がない。
- `Spec/` のすべての定義（型と文字の分類を除く）が、どれかの規則の行に現れる。`Eval` は、構成子ごとに現れる。
- Lean の名前と共有テストの名前が実在する（これまでどおり）。

箇条書き、表、段落（正例・誤例、注、設計意図、§4.1 の例の表を除く）には、導入の行か、その群のどれかの行に、規則 ID か範囲の印がなければならない。範囲の印は、`<!-- scope: intro -->`（見出しの導入）、`<!-- scope: cont -->`（直前の規則の続き）、`<!-- scope: out -->`（Lean の対象外で、`spec.md` が規範）である。印のない群は、`gen_e5.rb` が失敗にする。

検査していないこと：散文で書いた規範文に、印があるか（文の単位を機械で決められない）。構成子が共有テストの導出で使われるか（評価器に、使った規則を記録させる必要がある）。後者は、変異検査（下）が、実装について同じことを確かめる。

### 文法の値と `bnf.md`

`bnf.md` と `spec.md` の文法ブロックは、手で書かない。文法を Lean の値（`Spec/Bnf.lean` の `Bnf.rules`）として持ち、`gen_bnf.rb` が、`bnfdoc`（実行ファイル）の出力を、`<!-- bnf: 規則名... -->` のあとのブロックに書き出す。CI は `gen_bnf.rb --check` で、書き出した結果に差がないこと、すべての規則がちょうど 1 つのブロックに現れることを確かめる。

- 文法は、文字の列についての文脈自由文法で、演算子は連接、選択、`?`、`*`、`+`、除外（`A - RESERVED`）、`NOT_CONTAINING("s")` である。最長一致や「`]}` を含まない」は、注ではなく演算子で書く。`TEXT` は `{[` を含まない文字列、`COMMENT_CONTENT` は `]}` を含まない文字列である。
- コメントとデリミタエスケープは、`TAG_NODE` の 1 つとして文法に入った（`NODES ::= TEXT? (TAG_NODE TEXT?)*`）。ブロックの対応は、ブロックが `NODES` を内側に持つ形で、文法が強制する。
- `Matches`（`Spec/Bnf.lean`）は、式と文字列の関係で、文法の意味を決める。`BnfAccepts` は、入力が `TEMPLATE` に合うこと。
- 文脈自由文法で書けない制約は、引数名の重複の禁止だけで、`Bnf.constraints` と `bnf.md` の追加制約 (3) に文で書き、形式的には `ArgsDistinct`（`Spec/Bnf.lean`）で定義する。`BnfValid` は、文法の値と `ArgsDistinct` の両方に合うこと。

実装の構文判定との照合は、`check_bnf.rb` が行う。`bnfdoc json` で文法を読み、字句、文法の両方を、文字の位置ごとに調べる小さな照合器（`ends`）で、全列挙の入力が文法に合うかを求め、Lean ワーカーが構文エラーにするかどうかと比べる（パーシャルのない入力に限る）。PR では小さな N、夜間では大きな N で走らせる。実行した範囲（乖離 0）：文字の列の長さ 5（約 3.7 万件）、タグの形を作る文字の長さ 5（約 81 万件）、断片の列の長さ 3（約 7.6 万件）、include の列の長さ 3（約 30.5 万件）。照合器が検査として働くことは、除外の語を空にした変異で、乖離が出ることで確かめた。

証明したこと（`BnfLang.lean`、`BnfDocProofs.lean`、`BnfForward.lean`）：

- 字句の規則（`WS`、`IDENT`、`PATH`、`MODIFIER`、`NAME`、`INCLUDE_ARG(S)`）と、タグ 1 つの規則（変数、`unsecure`、`include`、`if`、`unless`、`each` の開きと閉じ、`else`、コメント、デリミタエスケープ）が表す言語は、`Grammar.lean`、`Lex.lean` の定義（`IsIdent`、`PathGram`、`NameGram`、`ArgsGram`、`TagGram`、`unlexTok`）と一致する。
- `bnf_of_loads`：字句規則と文法に合う入力（`Loads`）は、文法の値の `TEMPLATE` に合う。
- `bnf_forward`、`bnf_iff_shape`：文法の値に合う入力は、字句規則に合うトークン列に分かれ、タグの並びが（引数名の重複の禁止を除いて）文法に合う。逆も成り立つ。
- `loads_of_bnf`：文法の値に合い、`include` の引数名がどのタグでも重複しなければ（`ArgsDistinct`）、字句規則と文法に合う。
- `loads_argsDistinct`：字句規則と文法に合う入力は、`ArgsDistinct` を満たす（`include` のタグの読み方は、構文解析器 `parseTag` が 1 通りに決める）。
- `bnf_valid_iff`（`Theorems.lean` の `bnf_language_eq`）：`BnfValid`（文法の値に合い、`ArgsDistinct`）は、`Loads` と同値である。

これで、`bnf.md` の文法ブロックと、文法の外の制約（引数名の重複の禁止、`ArgsDistinct`）は、字句規則と文法（`Spec/`）に合う入力と、ちょうど一致する。全列挙の照合（`check_bnf.rb`）は、引数名の重複を、入力から数えて例外にしている。`spec.md` の文法ブロック（§4.2 の全体と、§4.4〜§4.5.5 の部分）も、同じ値から書き出す（`gen_bnf.rb`）ので、`bnf.md` と `spec.md` と Lean の文法は、1 か所の定義に集まる。

## 変異検査

`formal/mutation.rb` は、Lean の実装（字句、構文、評価、復号）を 1 か所ずつ書き換えた変異ワーカーに、共有テストと `spec.md` の例（約 390 件）を流す。結果が 1 件でも変われば、検出である。検出されない変異は、その規則の境界を固定する例が足りない印で、共有テストを足す（Rust と Ruby にも効く）。

- 変異は `formal/mutants.rb` に、規則 ID ごとに書く。すべての規則 ID（メタの 3 件を除く）が、変異を 1 つ以上持つか、`NO_MUTANT` に理由を書く。`ruby mutation.rb --check` が、この一覧と、`from` が 1 回だけ現れることを確かめる（PR で実行する）。
- 変異を流すと、ワーカーだけをビルドするので、証明は壊れても構わない。そのため、ワーカーは `Natsuzora.Run`（実行に必要な定義だけ）を import し、復号は `Natsuzora/Decode.lean` に分けてある。
- 検出されない変異は、等価な変異に限り `survives:` に理由を書いて許す。それ以外は失敗にする。
- 夜間（`nightly.sh mutation`）に、作業用の複製を 4 つ作って並列に走らせる。

結果は「段階 5 の結果」に書く。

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
- エラーの型は spec.md §6 の6分類とする。
- 共有テストの `error` は表で読み替え、テストのファイルは書き換えない。
- 比べるのは出力とエラーの正規名だけで、トークン列や AST は比べない。
- Lean は v4.34.1 に固定し、外部ライブラリは使わず標準のものだけで書く（`formal/lean-toolchain`、`formal/lake-manifest.json`）。証明に必要な補題は、標準にないものを自分で証明した。
- 全列挙の文字の種類と長さの上限は、「全列挙」に書いた範囲とする。夜間の CI でそれより大きく回す（`nightly.sh`）。

## まだ決めていないこと

- 段落の中の文ごとの印（段落ごとの印は付けた）。

## 実行時の注意

Lean ワーカーが対象外と答える入力は、いまはない。

## 非目標

- エラーメッセージの文言と位置情報の一致。
- `ParseError` と `ReservedWordError` の区別。差分テストが受け持つ。
- シンボリックリンクとファイルシステムに関わる include の安全性（§4.6.4）。
- リソースの上限（入れ子の深さ、出力の大きさ）。実装の責務とする。
- Natsuzora Contract の形式仕様。別に定義する（`spec/contract-formal.md`）。
