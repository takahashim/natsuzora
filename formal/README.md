# `formal/` の読み方

`formal/` は、Natsuzora 本体と Contract の形式仕様を Lean 4（`lean-toolchain` の版）で書いたものである。
意味論そのものの説明は `spec/formal.md`（本体）と `spec/contract-formal.md`（Contract）にある。
この文書は、Lean のコードを「どこから、どこまで読むか」を案内する。

## 3 つの層

コードは次の 3 層に分かれる。証明を読みたくない人は、主張（定理の文と `/--` の説明）だけを、
この層の順に読めばよい。

1. **規範の定義** — `Natsuzora/Spec/`。`spec.md` と `bnf.md` の規則を、そのまま型と関係で書いたもの。
   定理はなく、import も `Natsuzora.Spec.*` だけに限る（`check_spec.rb` が検査する）。
   ここが「何が正しいか」の正本である。
2. **実行する定義（実装）** — `Lexer.lean`、`Parser.lean`、`Eval.lean` など。
   仕様の定義を、そのまま実行できる全域関数で書き直したもの。入口は `render` と `renderBytes`。
3. **証明** — `*Proofs.lean`、`TrimSpec.lean`、`PrimSpec.lean` など。
   「実装と `Spec/` の定義は一致する」ことを、`_iff` の定理で示す。
   主張だけを集めた入口が `Theorems.lean` と `Contract/Theorems.lean` で、
   公理への依存は `Audit.lean` が調べる。

```text
Spec/ の定義（規範）        spec.md、bnf.md が正本
   ↕ 一致を証明する（*Proofs.lean の _iff）
実装の関数（そのまま実行する）
   ↕ 主張だけを集める
Theorems.lean / Contract/Theorems.lean
```

## 読む順序

1. `Natsuzora/Theorems.lean` — 主張だけ（12 本）。「何が証明されているか」が一望できる。
2. `Natsuzora/Spec/Types.lean` から `Spec/Lex.lean`、`Spec/Grammar.lean`、`Spec/Eval.lean`、
   `Spec/Trim.lean` の順 — 規範の定義。型と関係の名前が、以降のすべてに出てくる。
3. `Lexer.lean` → `Parser.lean` → `Eval.lean` — 実行する定義。`render` は字句・構文・データ検査・評価の順に呼ぶ。
4. 証明は、定理の主張と `/--` の説明だけを順に読む。`:= by` の証明本体は監査用であり、
   全体像を掴むためには読まなくてよい。気になる定理だけ本体を開く。
5. Contract は `Contract/Theorems.lean` → `Spec/Contract*.lean` → `Contract/*Proofs.lean` の順。

## 定理の主張の読み方

`Theorems.lean` の `tokenize_correct` を例にする。

```lean
theorem tokenize_correct (src : String) (toks : List Tok) :
    tokenize src = .ok toks ↔ WFToks toks ∧ unlex toks = src.toList
```

- `↔` は「同値」。左が成り立つことと右が成り立つことは同じ、という主張である。
  向きが違う 2 本の主張を 1 本にまとめてあることが多い。
- `∃ x, P x` は「条件 `P` を満たす `x` が存在する」。証明で値を見せるときは `⟨値, ...⟩` と書く。
- `∀ c ∈ xs, P c` は「`xs` のすべての要素 `c` について `P c`」。
- `A ∧ B` は「A かつ B」、`A ∨ B` は「A または B」。

証明の本体に出てくる主な書き方（代表例は定理名で示す）。

| 書き方 | 意味 | 代表例 |
|--------|------|--------|
| `:= rfl` | 計算すれば左右が一致する | `Proofs.lean` の `truthy_null` |
| `:= by decide` | 有限の検査をし尽くして確かめる | `Proofs.lean` の `truthy_str_empty` |
| `simp [f, h]` | 関数 `f` を開き、仮定 `h` も使って式を単純化する。「開いた定義」の一覧だと思ってよい | `Proofs.lean` の `truthy_int_ne` |
| `constructor` | `↔` や `∧` の目標を、方向ごとに分ける | `BnfLang.lean` の `matches_lit` |
| `intro h` / `rintro ⟨...⟩` | 仮定を取り出す。`⟨...⟩` は組の分解、`rfl` の形は等号による置換 | `Proofs.lean` の `escape_blocks` |
| `cases h with \| ...` | 帰納型の値（`Option`、エラー、トークンなど）を場合分けする | `ParseTag.lean` の `wsPlus_sound` |
| `induction ... with` | 帰納法。`ih` は「残りについての主張」で、再帰の1歩を表す | `Proofs.lean` の `mem_takeWhile_prop` |
| `obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩` | 存在（`∃`）を取り出し、等号で置き換える。燃料の証明での定型で、「燃料を 1 減らして 1 歩進める」と読む。`n = m + 1` の置き換えがその場で読める | `Contract/ParseProofs.lean` の `typeP_complete` ほか、`Contract/LexProofs.lean` の `lexGo_complete` |
| `split at h` | 関数の `if` / `match` で場合分けし、`h` が枝ごとに何を意味するか置く | `Contract/ParseProofs.lean` の `scalar_sound` |
| `by_cases h : P` | 「P か、そうでないか」で場合分けする | `LexProofs.lean` の `encText_append'` |
| `omega` | 整数・自然数の不等式を解く。燃料の長さの不等式から「燃料が正しい」ことを示すのにも使う | `Contract/ParseProofs.lean` の `obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩` |
| `rw [h]` | 等号 `h` で式を書き換える | `Theorems.lean` の `tokenize_correct` |
| `exact t` | 項 `t` が目標そのものだと示す | 全体 |
| `t <;> s` | `t` で出たすべての場合に `s` を適用する | `BnfForward.lean` の `mod_tagChar` の `cases h <;> simp [TagChar]` |
| `·` で始まる行 | 場合分けの枝や、方向ごとの証明を並べる | `BnfLang.lean` の `matches_lit` |
| `exact absurd e (by decide)` | その枝は有限検査で矛盾するので、ありえない枝として閉じる | `ContractBnfProofs.lean` の `tokRule_comment` |

変数名の約束は、概ね次のとおり。`h` は仮定、`hc` は文字についての仮定など、
対象の頭文字を添えたものが多い。`rfl` と名づけられた仮定はない（等号はパターンで置換する）。

## 名前規則

- `_iff`：`↔` の形の定理。「実装が成功すること」と「仕様に合うこと」の一致と言う。
- `_sound`：実装が成功すれば仕様に合う（`Contract/Parse.lean` の `scalar_sound` など）。
  `_complete` は逆向き。
- `...Spec` の関係（`TruthySpec`、`EscapeSpec`、`TrimRel` など）：
  `spec.md` の表や規則を、そのまま関係として書いたもの。実装の関数とは別に書く。
- `_F`：関数で書いた中間版（`EvalF`、`LoadsF`、`WFToksF`）。
  `_I`：独立版。実装の関数を一切使わず、`Spec/` の関係だけで書く（`eval_iff`、`render_iff_I`）。
  対応は `Independent.lean` の `*_I_iff` が示す。
- `kw_`：キーワード1語の文字についての補題（`BnfForward.lean` の `kw_tagChar` など）。

## 補題の置き方

主張が手順そのものの説明になるような繰り返しは、名前付きの補題に切り出す。
たとえば `Proofs.lean` の `mem_takeWhile_prop`（`takeWhile` に残る文字は条件を満たす）は、
`ParseTag.lean` などからも使われる。使う側は名前と主張だけ読めばよい。

切り出さないものもある。燃料を 1 減らす `obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩` は、
現場で「`n` を `m + 1` に置き換える」ことがそのまま読める 1 行の定型であり、
補題名にしても意味が増えないため、切り出さずに残してある（読み方は上の表）。
1 回だけの `simp` も、切り出すと行が増えるだけで読みにくい。
補題は使うファイルに置く（共通化のために import を増やさない。`check.sh` は依存の順に
1 モジュールずつ作るため、import の順序にも制約がある）。

新しい補題を足したら、その補題の `/--` と、使う側の定理の主張だけを再度読んで、
流れが分かるか確認する。

## ファイルの早見表

| 層 | ファイル | 中身 |
|----|----------|------|
| 規範 | `Natsuzora/Spec/*.lean`（17 ファイル） | 型と関係の定義だけ。`Types`、`Lex`、`Grammar`、`Eval`、`Render`、`Trim`、`Prim`、`Bnf`、`Utf8`、`Chars` と、Contract の `ContractTypes`、`ContractLex`、`ContractParse`、`ContractValidate`、`ContractSyntax`、`ContractRelaxed`、`ContractBnf` |
| 実装 | `Error.lean`、`Value.lean`、`Lexer.lean`、`Parser.lean`、`Eval.lean`、`RenderBytes.lean`、`Utf8.lean`、`Literal.lean`、`Decode.lean`、`Run.lean` | `render` までの全域関数。`Utf8.lean` はバイト列の復号も含む |
| 実装（Contract） | `Contract/Ast.lean`、`Contract/Lex.lean`、`Contract/Parse.lean`、`Contract/Validate.lean`、`Contract/Run.lean` | Contract の字句・パース・検証と入口 |
| 仕様として書いた関係 | `Grammar.lean`、`LexGrammar.lean`、`TrimSpec.lean`、`PrimSpec.lean`、`Semantics.lean`、`Independent.lean` | `bnf.md` と `spec.md` の表を関係で書き直したもの。人手で見比べて意味を保証する部分（`spec/formal.md` 参照） |
| 証明 | `Proofs.lean`、`LexProofs.lean`、`TrimProofs.lean`、`ParseTag.lean`、`ParseBlocks.lean`、`SemanticsProofs.lean`、`SemanticsProperties.lean`、`BnfLang.lean`、`BnfDocProofs.lean`、`BnfForward.lean`、`EndToEnd.lean`、`SpecLemmas.lean` | 本体の一致と性質 |
| 証明（Contract） | `Contract/LexProofs.lean`、`Contract/ParseProofs.lean`、`Contract/ValidateProofs.lean`、`Contract/RefsProofs.lean`、`ContractBnfProofs.lean`、`ContractCleanProofs.lean` | Contract の一致 |
| 主張の入口 | `Theorems.lean`、`Contract/Theorems.lean`、`Audit.lean` | 主張だけの一覧と、公理の検査 |
| 例 | `RenderExamples.lean`、`RenderInclude.lean`（手書き）、`SpecAccepts.lean`、`SpecRender.lean`、`RenderGolden.lean`、`Shared/*.lean`（生成） | 共有テストと仕様例を、定理の形にしたもの |
| 入口プログラム | `Worker/Main.lean`、`Worker/ContractMain.lean`、`Enum/Main.lean`、`Front/Main.lean`、`BnfDoc/Main.lean` | difftest ワーカー、全列挙、文法の書き出し |
| 検査と生成 | `check.sh`、`guard.sh`、`check_spec.rb`、各種 `gen_*.rb`、`mutation*.rb`、`nightly.sh` | 証明の検査と、生成物の再生成。生成ファイルは手で直さない |

生成ファイル（`Shared/*.lean`、`RenderGolden.lean`、`SpecAccepts.lean`、`SpecRender.lean`）は
手で編集しない。対応する生成スクリプト（`gen_golden.rb`、`gen_spec_examples.rb`）を実行して再生成する。
`spec/formal.md` の E5 対応表に行番号が書かれているため、定義の行がずれたら `gen_e5.rb` を実行する。

## 検査

```bash
cd formal
./check.sh   # ruby check_spec.rb、モジュール順のビルド、Audit.lean の公理検査、共有テスト
```

`Spec/` に定理や実装の道具（`partial`、`axiom`、`sorry` など）を書くことはできない
（`check_spec.rb`）。証明に `sorry` や独自の公理を使うこともない（`Audit.lean` が検査する）。
