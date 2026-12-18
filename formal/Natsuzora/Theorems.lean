import Natsuzora.RenderBytes
import Natsuzora.Literal
import Natsuzora.BnfDocProofs
import Natsuzora.BnfForward
import Natsuzora.ContextTrace

/-! 実装と参照仕様（`Spec/`）の一致と、参照仕様の上の主な性質を、主張だけ並べる。

ここに並ぶ定理の主張に現れる名前は、実装の `render`、`renderBytes`、`tokenize`、`applyTrim`、`parse` と、
`Spec/` の定義だけである。証明は各ファイルにある。`Audit.lean` が、この一覧の公理を調べる。

証明の本文を読みたくない人は、このファイルの主張と、対応する `Spec/` の定義だけを読めばよい。
読み方と用語は `formal/README.md` にまとめた。 -/

namespace Natsuzora

variable {P : Policy}

/-- 実装の `render` は、参照仕様 `RenderSpec` とちょうど一致する。 -/
theorem render_correct (src : String) (data : Value) (ps : List (String × String)) (P : Policy)
    (o : Outcome) : render src data ps P = o ↔ RenderSpec P src data ps o :=
  render_iff_I src data ps P o

/-- 実装の `renderBytes`（バイト列の入口）は、参照仕様 `RenderBytesSpec` とちょうど一致する。 -/
theorem render_bytes_correct (bs : List Nat) (data : Value) (pbs : List (String × List Nat))
    (P : Policy) (o : Outcome) : renderBytes bs data pbs P = o ↔ RenderBytesSpec P bs data pbs o :=
  renderBytes_iff (P := P) bs data pbs o

/-- 字句解析：成功する入力は、字句規則に合うトークン列を文字列に戻したものに限り、トークン列は一意。 -/
theorem tokenize_correct (src : String) (toks : List Tok) :
    tokenize src = .ok toks ↔ WFToks toks ∧ unlex toks = src.toList := by
  rw [tokenize_iff, wfToksI_iff]

/-- trim：実装の `applyTrim` は、参照仕様 `TrimRel`（2 つの走査）とちょうど一致する。 -/
theorem trim_correct (toks : List Tok) (items : List Item) :
    applyTrim toks = items ↔ TrimRel toks items := by
  rw [trimRel_iff, applyTrim_eq_trimSpec]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- 構文解析：実装の `parse` は、文法 `Derives` とちょうど一致する。 -/
theorem parse_correct (items : List Item) (ns : List Node) :
    parse items = some ns ↔ Derives items ns :=
  parse_iff items ns

/-- 参照仕様は、同じ入力に結果を 1 つしか持たない。 -/
theorem render_deterministic {src : String} {data : Value} {ps : List (String × String)}
    {o1 o2 : Outcome} (h1 : RenderSpec P src data ps o1) (h2 : RenderSpec P src data ps o2) :
    o1 = o2 :=
  renderSpecI_deterministic h1 h2

/-- どの入力にも、参照仕様の結果がある。 -/
theorem render_total (src : String) (data : Value) (ps : List (String × String)) :
    ∃ o, RenderSpec P src data ps o :=
  ⟨render src data ps P, (render_iff_I src data ps P _).mp rfl⟩

/-- `unsecure` を使わなければ、出力の `<`、`>`、`"`、`'` は、テンプレートかパーシャルのテキストに書かれたもの。 -/
theorem render_xss_safe (ps : List (String × String)) (hps : PartialsSafe ps)
    {stack : List String} {env : Env} {st : Html} {j : Judge} {r : Except Error String}
    (h : Eval P ps stack env st j r) :
    JSafe j → ∀ out, r = .ok out → ∀ c ∈ out.toList, isSpecial c = true →
      c ∈ JChars j ∨ PartialChars ps c :=
  xssI_safe ps hps h

/-- 出力は、テキスト、エスケープしたデータ、`unsecure` が出力するデータの連結。 -/
theorem render_provenance (ps : List (String × String))
    {stack : List String} {env : Env} {st : Html} {j : Judge} {r : Except Error String}
    (h : Eval P ps stack env st j r) :
    ∀ out, r = .ok out → ∃ segs : List Seg, out = String.join (segs.map Seg.out) ∧
      ∀ seg ∈ segs, SegOk ps j seg :=
  provenanceI ps h

/-- `unsecure` を使わなければ、データがそのまま入る部品は存在しない。 -/
theorem render_provenance_safe (ps : List (String × String)) (hps : PartialsSafe ps)
    {stack : List String} {env : Env} {st : Html} {j : Judge} {r : Except Error String}
    (h : Eval P ps stack env st j r) (hj : JSafe j) (out : String) (hr : r = .ok out) :
    ∃ segs : List Seg, out = String.join (segs.map Seg.out) ∧
      ∀ seg ∈ segs, (∃ s, seg = .text s ∧ (s ∈ JTexts j ∨ PartialText ps s)) ∨ ∃ s, seg = .esc s :=
  provenanceI_safe ps hps h hj out hr

/-- 任意の文字列は、リテラルとして出力できる。 -/
theorem literal_output (P : Policy) (s : String) (kvs : List (String × Value)) (hd : RootOk (.obj kvs))
    (ps : List (String × String))
    (hk : (analyzeNodes P .data (if s = "" then [] else [Node.text s])).isSome) :
    render (literalSource s) (.obj kvs) ps P = .ok s :=
  literal_render P s kvs hd ps hk

/-- `bnf.md` の文法ブロックと、文法の外の制約（引数名の重複の禁止）は、字句規則と文法（`Spec/`）に合う入力と、
ちょうど一致する。 -/
theorem bnf_language_eq (src : String) : BnfValid src ↔ ∃ nodes, Loads src nodes :=
  bnf_valid_iff src

/-! ## 出力の文脈（§4.7）

属性を経由したスクリプトの実行を防ぐ仕組み（§4.7）の性質。規則は固定で、利用者は、変数展開を書けない属性を足すこと
だけができる（`P`：追加で禁止する属性）。証明の部品は、`ContextSim.lean`、`ContextUrl.lean`、`ContextValue.lean`、
`ContextStatements.lean`、`ContextTrace.lean` にあり、ここには主張だけを並べる。

安全性の主張は、出力を部品（テキスト、エスケープしたデータ、`unsecure` のデータ）の列として読む。その列は、評価の
トレース（`RenderSegs`。`ContextTrace.lean` の `EvalSegs` は、`Spec/Eval.lean` の `Eval` の成功する規則と 1 対 1 に
対応し、テキストの節点を `.text`、変数展開の値（文字列化してエスケープする前）を `.esc`、`unsecure` の値を `.raw` に
する）でなければならない。トレースは、`render` の出力にちょうど連結し（`render_trace_sound`）、`render` が成功すれば
存在する（`render_trace_exists`）。安全性は、どのトレースについても成り立つ（`render_trace_safe`）。

この節の定理が保証しないこと：
- `unsecure` を使うテンプレート（前提 `hj`）。テンプレートの作成者は信頼する（§4.7 の冒頭）。
- 出力の読み方（`bStep`。§4.7.2 の状態機械）が、ブラウザの字句解析と一致すること。
- 文字参照を戻すことと、HTML パーサの文字の前処理（NUL の置き換えなど）。データは、ブラウザが戻した元の文字列として
  数える。
- テンプレートが自分で書いたスキーム（主張の `browserScheme (leadText r)`）。 -/

/-- 描画のトレースの部品を連結したものは、`render` の出力である（トレースは、実際の評価を表す）。 -/
theorem render_trace_sound {src : String} {data : Value} {ps : List (String × String)} {segs : List Seg}
    (h : RenderSegs P src data ps segs) : render src data ps P = .ok (String.join (segs.map Seg.out)) :=
  renderSegs_sound h

/-- `render` が成功すれば、その出力を部品に分けた描画のトレースがある。 -/
theorem render_trace_exists {src : String} {data : Value} {ps : List (String × String)} {out : String}
    (h : render src data ps P = .ok out) :
    ∃ segs, RenderSegs P src data ps segs ∧ out = String.join (segs.map Seg.out) :=
  renderSegs_complete h

/-- 出力の安全性（トレースの上）：`unsecure` を使わないテンプレートの、どの描画のトレースも、テンプレートのテキストと
エスケープしたデータの部品だけからなり、次が成り立つ。
- データは、テキスト、不正なコメント、`plaintext`、`script` と `style` 以外の生テキストの先頭、JS の属性（`jsAttr`：
  `on` で始まる属性、`srcdoc` など、`script` の `src`、`base` の `href`。指定で許した `data-` 属性を除く）でも追加で
  禁止した属性（`extraForbidden P`）でもない属性の、引用符で囲んだ値にだけ入る（`dataSpots`：出力を先頭から読んで、
  データの直前の状態）。その値の分類は、§4.7.7 の分類（`attrKind P`）で、JS の属性でない。指定で許した `data-` 属性も、
  URL の属性や `style` の属性の名前に当たれば、その分類になり、次の 2 つの主張の対象になる。
- 閉じた URL の属性の値（`urlRuns`：テンプレートのテキストとデータの列。値の文字列は `flat r`）のスキームは、`http`、
  `https`、`mailto`、`tel` のどれかか、その値の最初のデータより前のテンプレートのテキスト（`leadText r`）だけで決まる
  もの。
- `style` 属性の値に入ったデータ（`styleData`）は、ASCII の英数字、空白、`#`、`%`、`.`、`,`、`-`、`_`（`cssChar`）
  だけでできている。 -/
theorem render_trace_safe {src : String} {data : Value} {ps : List (String × String)} {segs : List Seg}
    (hps : PartialsSafe ps) (hj : ∀ nodes, Loads src nodes → NoUnsecureNodes nodes)
    (h : RenderSegs P src data ps segs) :
      (∀ seg ∈ segs, (∃ s, seg = .text s) ∨ ∃ s, seg = .esc s) ∧
      -- (1) データが入る位置
      (∀ st s, (st, s) ∈ dataSpots P segs →
        st = .data ∨ st = .bogus ∨ st = .plaintext ∨
        (∃ name, st = .raw name 0 ∧ name ≠ "script".toList ∧ name ≠ "style".toList) ∨
        (∃ e i n q k u, st = .tag e i (.quoted n q k u) ∧ k = attrKind P e n ∧ k ≠ .js ∧
          (jsAttr e n = false ∨ dataAllowed P n = true) ∧ extraForbidden P st = false)) ∧
      -- (2) URL の属性の値のスキーム
      (∀ r ∈ urlRuns P segs, ∀ sch, browserScheme (flat r) = some sch →
        sch ∈ ["http", "https", "mailto", "tel"].map String.toList ∨ browserScheme (leadText r) = some sch) ∧
      -- (3) `style` 属性の値に入るデータ
      (∀ s ∈ styleData P segs, ∀ c ∈ s.toList, cssChar c = true) :=
  have hs := renderSegs_safe hps hj h
  ⟨hs.1, outputSafe_of_segsOk hs.2⟩

/-- 出力の安全性：`unsecure` を使わないテンプレートの描画が成功したとき、出力は、描画のトレース（`RenderSegs`）の部品の
連結で、そのトレースについて `render_trace_safe` の主張が成り立つ。 -/
theorem render_output_safe {src : String} {data : Value} {ps : List (String × String)} {out : String}
    (hps : PartialsSafe ps) (hj : ∀ nodes, Loads src nodes → NoUnsecureNodes nodes)
    (h : render src data ps P = .ok out) :
    ∃ segs : List Seg, RenderSegs P src data ps segs ∧ out = String.join (segs.map Seg.out) ∧
      (∀ seg ∈ segs, (∃ s, seg = .text s) ∨ ∃ s, seg = .esc s) ∧
      -- (1) データが入る位置
      (∀ st s, (st, s) ∈ dataSpots P segs →
        st = .data ∨ st = .bogus ∨ st = .plaintext ∨
        (∃ name, st = .raw name 0 ∧ name ≠ "script".toList ∧ name ≠ "style".toList) ∨
        (∃ e i n q k u, st = .tag e i (.quoted n q k u) ∧ k = attrKind P e n ∧ k ≠ .js ∧
          (jsAttr e n = false ∨ dataAllowed P n = true) ∧ extraForbidden P st = false)) ∧
      -- (2) URL の属性の値のスキーム
      (∀ r ∈ urlRuns P segs, ∀ sch, browserScheme (flat r) = some sch →
        sch ∈ ["http", "https", "mailto", "tel"].map String.toList ∨ browserScheme (leadText r) = some sch) ∧
      -- (3) `style` 属性の値に入るデータ
      (∀ s ∈ styleData P segs, ∀ c ∈ s.toList, cssChar c = true) :=
  have ⟨segs, ht, ho⟩ := renderSegs_complete h
  ⟨segs, ht, ho, render_trace_safe hps hj ht⟩

/-- URL の検査の健全性（§4.7.4）：URL の属性の値を、テンプレートのテキスト（`txt`）とデータ（`dat`）の列として、先頭から
文脈エラーなく読めたとき（`urlRun`。テキストは `urlStep`、データは `varOk` と同じ検査 `urlOk`）、ブラウザがその値から
取り出すスキームは、許すもの（`schemeOk`）か、最初のデータより前のテンプレートのテキストだけで決まるもの。
`render_output_safe` の (2) を、`render` から切り離して、検査だけについて述べたもの。 -/
theorem url_scheme_sound (ps : List UPiece) (u' : UrlPos) (h : urlRun (.head []) ps = some u') (sch : List Char)
    (hb : browserScheme (flat ps) = some sch) :
    schemeOk sch = true ∨ browserScheme (leadText ps) = some sch :=
  url_scheme_sound_core ps u' h sch hb

/-- 文脈エラーは、データによらない。出力の文脈の解析（§4.7.1）が失敗するテンプレートは、入力データとパーシャルが
何であっても `ContextError` になる（評価されない分岐にあっても）。 -/
theorem render_context_data_independent {src : String} {nodes : List Node} (hl : Loads src nodes)
    (hk : analyzeNodes P .data nodes = none) (data : Value) (ps : List (String × String)) :
    render src data ps P = .error .context :=
  (render_correct src data ps P _).mpr (.context nodes hl hk)

end Natsuzora
