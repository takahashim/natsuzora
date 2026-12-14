import Natsuzora.RenderBytes
import Natsuzora.Literal
import Natsuzora.BnfDocProofs
import Natsuzora.BnfForward
import Natsuzora.ContextFloor
import Natsuzora.ContextStatements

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

属性を経由したスクリプトの実行を防ぐ仕組み（§4.7）の性質。読む順番は、第1層（既定の方針）、必要なら第2層（方針を
変えたとき）。証明の部品（第3層）は、`ContextSim.lean`、`ContextUrl.lean`、`ContextValue.lean`、`ContextTighten.lean`、
`ContextStatements.lean` にあり、ここには主張だけを並べる。

この節の定理が保証しないこと：
- `unsecure` を使うテンプレート（前提 `hj`）。
- 出力の読み方（`bStep`。§4.7.2 の状態機械）が、ブラウザの字句解析と一致すること。
- 文字参照を戻すことと、HTML パーサの文字の前処理（NUL の置き換えなど）。データは、ブラウザが戻した元の文字列として
  数える。
- テンプレートが自分で書いたスキーム（主張の `browserScheme l`）。 -/

/-! ### 第1層：既定の方針 -/

/-- 既定の方針の出力の安全性：`unsecure` を使わないテンプレートを既定の方針で描画し、成功したとき、出力は、テンプレートの
テキストとエスケープしたデータの部品の連結で、次が成り立つ。
- データは、テキスト、不正なコメント、`plaintext`、`script` と `style` 以外の生テキストの先頭、既定で禁止していない属性
  （`defaultForbidden`：`on` で始まる属性、`srcdoc` など、`script` の `src`、`base` の `href`）の引用符で囲んだ値にだけ
  入る（`dataSpots`：出力を先頭から読んで、データの直前の状態）。
- 閉じた URL の属性の値（`urlRuns`：テンプレートのテキストとデータの列。値の文字列は `flat r`）のスキームは、`http`、
  `https`、`mailto`、`tel` のどれかか、その値の最初のデータより前のテンプレートのテキスト（`leadText r`）だけで決まるもの。
- `style` 属性の値に入ったデータ（`styleData`）は、CSS の値の検査（`cssOk`）に通る。 -/
theorem default_output_safe {src : String} {data : Value} {ps : List (String × String)} {out : String}
    (hps : PartialsSafe ps) (hj : ∀ nodes, Loads src nodes → NoUnsecureNodes nodes)
    (h : render src data ps defaultPolicy = .ok out) :
    ∃ segs : List Seg, out = String.join (segs.map Seg.out) ∧
      (∀ seg ∈ segs, (∃ s, seg = .text s) ∨ ∃ s, seg = .esc s) ∧
      -- (1) データが入る位置
      (∀ st s, (st, s) ∈ dataSpots segs →
        st = .data ∨ st = .bogus ∨ st = .plaintext ∨
        (∃ name, st = .raw name 0 ∧ name ≠ "script".toList ∧ name ≠ "style".toList) ∨
        (∃ e i n q k u, st = .tag e i (.quoted n q k u) ∧ defaultForbidden e n = false)) ∧
      -- (2) URL の属性の値のスキーム
      (∀ r ∈ urlRuns segs, ∀ sch, browserScheme (flat r) = some sch →
        sch ∈ ["http", "https", "mailto", "tel"].map String.toList ∨ browserScheme (leadText r) = some sch) ∧
      -- (3) `style` 属性の値に入るデータ
      (∀ s, s ∈ styleData segs → cssOk s = true) :=
  defaultOutputSafe hps hj h

/-! ### 第2層：方針を変えたとき

緩めた方針 `P` でも、第1層と同じ形の保証が、`P` の一覧について残る（`render_output_safe`）。方針を締めても、通るものは
増えない（`policy_tighter`）。どう緩めても、越えられない床がある（`policy_floor_*`）。 -/

/-- 一般の方針の出力の安全性：第1層の主張の、既定の一覧を、方針 `P` の一覧に読み替えたもの。データは、変数展開を書ける
位置（`varPos`：`P` が禁止していない属性の値など）に入り、閉じた URL の属性の値のスキームは、`P` が許すもの（`schemeOk`）か、
テンプレートのテキストだけで決まるもので、CSS の値の属性に入ったデータは、`cssOk` に通る。 -/
theorem render_output_safe {src : String} {data : Value} {ps : List (String × String)} {out : String}
    (hps : PartialsSafe ps) (hj : ∀ nodes, Loads src nodes → NoUnsecureNodes nodes)
    (h : render src data ps P = .ok out) :
    ∃ segs : List Seg, out = String.join (segs.map Seg.out) ∧
      (∀ seg ∈ segs, (∃ s, seg = .text s) ∨ ∃ s, seg = .esc s) ∧
      (∀ st s, (st, s) ∈ dataSpotsOf P segs → varPos st = true) ∧
      (∀ r ∈ urlRunsOf P segs, ∀ sch, browserScheme (flat r) = some sch →
        schemeOk P sch = true ∨ browserScheme (leadText r) = some sch) ∧
      (∀ s, s ∈ cssDataOf P segs → cssOk s = true) := by
  obtain ⟨segs, ho, ht, h1, h2, h3⟩ := renderOutputSafeP (P := P) hps hj h
  exact ⟨segs, ho, ht, fun st s hp => (h1 (st, s) hp).1, h3, h2⟩

/-- URL の検査の健全性（§4.7.4）：URL の属性の値を、テンプレートのテキスト（`txt`）とデータ（`dat`）の列として、先頭から
文脈エラーなく読めたとき（`urlRun`。テキストは `urlStep`、データは `varOk` と同じ検査 `urlOk`）、ブラウザがその値から
取り出すスキームは、方針の許すものか、最初のデータより前のテンプレートのテキストだけで決まるもの。`render_output_safe` の
URL の部分を、`render` から切り離して、検査だけについて述べたもの。 -/
theorem url_scheme_sound (P : Policy) (ps : List UPiece) (u' : UrlPos)
    (h : urlRun P (.head []) ps = some u') (sch : List Char)
    (hb : browserScheme (flat ps) = some sch) :
    schemeOk P sch = true ∨ browserScheme (leadText ps) = some sch :=
  url_scheme_sound_core P ps u' h sch hb

/-- 方針の単調性（§4.7.7）：`P'` が `P` より厳しい（`Tighter`：どの要素と属性でも、分類が厳しく、許すスキームが部分集合）とき、
`P'` で描画が成功すれば、`P` でも、同じ出力で成功する。方針を締めても、通るものは増えない。禁止にした URL の属性は、禁止の
URL になり（spec.md §4.7.7）、値の中のテンプレートのテキストへの制限は、緩まない。 -/
theorem policy_tighter {P' P : Policy} (ht : Tighter P' P) {src : String} {data : Value}
    {ps : List (String × String)} {out : String} (h : render src data ps P' = .ok out) :
    render src data ps P = .ok out :=
  render_tighter ht h

/-- 系：禁止する属性、禁止する接頭辞、禁止する要素の属性を足し、許すスキームを減らす（CSS、URL の一覧は、そのまま）のは、
方針を締めることである。 -/
theorem policy_tighter_of_lists {P' P : Policy} (h1 : ∀ a ∈ P.forbiddenAttrs, a ∈ P'.forbiddenAttrs)
    (h2 : ∀ a ∈ P.forbiddenPrefixes, a ∈ P'.forbiddenPrefixes)
    (h3 : ∀ a ∈ P.forbiddenElemAttrs, a ∈ P'.forbiddenElemAttrs)
    (h4 : P'.cssAttrs = P.cssAttrs) (h5 : P'.urlAttrs = P.urlAttrs) (h6 : P'.urlParts = P.urlParts)
    (h7 : ∀ a ∈ P'.schemes, a ∈ P.schemes) {src : String} {data : Value}
    {ps : List (String × String)} {out : String} (h : render src data ps P' = .ok out) :
    render src data ps P = .ok out :=
  render_tighter (tighter_of_lists h1 h2 h3 h4 h5 h6 h7) h

/-- 方針の床（§4.7.7）：`script` と `style` の生テキストには、方針がどうであれ、終了タグのどこまで読んでいても、
変数展開を書けない。 -/
theorem policy_floor_raw_text (k : Nat) :
    varPos (.raw "script".toList k) = false ∧ varPos (.raw "style".toList k) = false :=
  varPos_script_style k

/-- 方針の床（§4.7.4）：方針が許すスキームに、`javascript` と `vbscript` は入らない。 -/
theorem policy_floor_scheme (P : Policy) {sch : List Char} (h : schemeOk P sch = true) :
    sch ≠ "javascript".toList ∧ sch ≠ "vbscript".toList :=
  schemeOk_floor P h

/-- 方針の床（§4.7.4）：URL の値の先頭に置いた変数展開は、検査する値が `javascript:` か `vbscript:` で始まるなら、
方針がどうであれ通らない。`t` は検査する値（接頭辞 `p` に、タブと改行を除いて小文字にした値をつなぎ、`p` が空なら
先頭の空白と制御文字を除く）。 -/
theorem policy_floor_url (P : Policy) (p : List Char) (s : String) (t : List Char)
    (ht : t = match p with
      | [] => (lowerName (s.toList.filter fun c => !isTabOrNewline c)).dropWhile
          (fun (c : Char) => decide (c.toNat ≤ 0x20))
      | _ => p ++ lowerName (s.toList.filter fun c => !isTabOrNewline c))
    (sch r : List Char) (hs : sch = "javascript".toList ∨ sch = "vbscript".toList)
    (htr : t = sch ++ ':' :: r) : urlOk P (some p) s = false :=
  urlOk_script_scheme P p s t ht sch r hs htr

/-- 文脈エラーは、データによらない。出力の文脈の解析（§4.7.1）が失敗するテンプレートは、入力データとパーシャルが
何であっても `ContextError` になる（評価されない分岐にあっても）。 -/
theorem render_context_data_independent {src : String} {nodes : List Node} (hl : Loads src nodes)
    (hk : analyzeNodes P .data nodes = none) (data : Value) (ps : List (String × String)) :
    render src data ps P = .error .context :=
  (render_correct src data ps P _).mpr (.context nodes hl hk)

end Natsuzora
