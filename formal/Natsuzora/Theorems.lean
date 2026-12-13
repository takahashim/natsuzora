import Natsuzora.RenderBytes
import Natsuzora.Literal
import Natsuzora.BnfDocProofs
import Natsuzora.BnfForward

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

end Natsuzora
