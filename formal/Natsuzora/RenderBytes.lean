import Natsuzora.Literal
import Natsuzora.Utf8

/-! 入力がバイト列のときの `render`（`spec/spec.md` 2.0）。

テンプレートとパーシャルは、バイト列として受け取り、字句解析より先に、全体が有効な UTF-8 であるかを
1 回だけ検査する。無効なら、構文エラー（普通の Parse エラー）である。

- テンプレートが無効なら、字句解析も、入力データの検査も、評価もしないで、構文エラーを返す
  （`renderBytes_invalid`）。
- パーシャルは、`include` を評価する時点で読み込むので、無効なパーシャルが構文エラーになるのも、
  その時点である（評価されない分岐の `include` は、エラーにならない）。モデルでは、無効なバイト列を、
  字句解析に必ず失敗する本文（`{[` だけ）に置き換えて、既存の「パーシャルの構文が正しくない」規則に
  乗せる。そのとき、結果が構文エラーになることを `include_invalid_partial` で示す。
- 有効なら、文字の列に復号した文字列を、今までどおり描画する（`renderBytes_valid`）。 -/

namespace Natsuzora

/-- パーシャルのバイト列を、読み込む本文にする：無効なら、字句解析に必ず失敗する `{[`。 -/
def partialSource (bs : List Nat) : String :=
  match decodeUtf8 bs with
  | some cs => String.ofList cs
  | none => "{["

/-- バイト列の入力の描画。 -/
def renderBytes (bs : List Nat) (data : Value) (pbs : List (String × List Nat)) : Outcome :=
  match decodeUtf8 bs with
  | none => .error .parse
  | some cs => render (String.ofList cs) data (pbs.map fun (k, b) => (k, partialSource b))

/-- 無効な UTF-8 のテンプレートは、入力データやパーシャルが何であっても、構文エラーである。 -/
theorem renderBytes_invalid (bs : List Nat) (hbs : ¬ ValidUtf8 bs) (data : Value)
    (pbs : List (String × List Nat)) : renderBytes bs data pbs = .error .parse := by
  unfold renderBytes
  rw [(decodeUtf8_none_iff bs).mpr hbs]

/-- 有効なら、復号した文字列を、今までどおり描画する。 -/
theorem renderBytes_valid (cs : List Char) (data : Value) (pbs : List (String × List Nat)) :
    renderBytes (encodeChars cs) data pbs =
      render (String.ofList cs) data (pbs.map fun (k, b) => (k, partialSource b)) := by
  unfold renderBytes
  rw [(decodeUtf8_iff _ cs).mpr rfl]

/-- 有効な UTF-8 で書いたテンプレートの描画は、どの文字列も、リテラルとして出力できる（`literal_render`
のバイト列版）。 -/
theorem renderBytes_literal (s : String) (kvs : List (String × Value)) (hd : RootOk (.obj kvs))
    (pbs : List (String × List Nat)) :
    renderBytes (encodeChars (literalSource s).toList) (.obj kvs) pbs = .ok s := by
  rw [renderBytes_valid, String.ofList_toList]
  exact literal_render s kvs hd _

/-- `{[` だけの本文は、字句解析に失敗するので、読み込めない。 -/
theorem unclosed_not_loads : ¬ ∃ nodes, LoadsI "{[" nodes := by
  intro h
  obtain ⟨nodes, hl⟩ := h
  have := (frontEnd_none_iff "{[").mp (by decide)
  exact this ⟨nodes, (loadsI_iff _ _).mpr hl⟩

theorem partialSource_invalid (bs : List Nat) (h : ¬ ValidUtf8 bs) : partialSource bs = "{[" := by
  unfold partialSource; rw [(decodeUtf8_none_iff bs).mpr h]

theorem lookup_partialSource (pbs : List (String × List Nat)) (name : String) :
    (pbs.map fun (k, b) => (k, partialSource b)).lookup name = (pbs.lookup name).map partialSource := by
  induction pbs with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨k, b⟩ := p
    simp only [List.map_cons, List.lookup]
    cases name == k <;> simp_all

/-- 無効な UTF-8 のパーシャルを `include` すると、（循環参照でなければ）構文エラーになる。
引数の評価より先に起きる（4.6.2.1）。 -/
theorem include_invalid_partial (pbs : List (String × List Nat)) (stack : List String)
    (env : Env) (name : String) (args : List (String × Path)) (bs : List Nat)
    (hc : name ∉ stack) (hl : pbs.lookup name = some bs) (hbs : ¬ ValidUtf8 bs) :
    EvalI (pbs.map fun (k, b) => (k, partialSource b)) stack env (.node (.includeN name args))
      (.error .parse) := by
  refine EvalI.include_syntax stack env name args "{[" hc ?_ unclosed_not_loads
  apply (lookup_iff _ _ _).mp
  rw [lookup_partialSource, hl]
  simp [partialSource_invalid bs hbs]

/-- 復号に失敗するテンプレートは、構文エラー（`renderBytes_invalid` の、計算で確かめる形）。 -/
theorem renderBytes_none {bs : List Nat} (h : decodeUtf8 bs = none) (data : Value)
    (pbs : List (String × List Nat)) : renderBytes bs data pbs = .error .parse := by
  unfold renderBytes; rw [h]

/-- 復号した文字列と、読み込む本文の一覧が分かっているときの、`renderBytes` の評価（共有テストの例で使う）。 -/
theorem renderBytes_eval {bs : List Nat} {s : String} {pbs : List (String × List Nat)}
    {ps : List (String × String)} (h : decodeUtf8 bs = some s.toList)
    (hp : (pbs.map fun (k, b) => (k, partialSource b)) = ps) (data : Value) :
    renderBytes bs data pbs = render s data ps := by
  unfold renderBytes; rw [h]; simp only [String.ofList_toList]; rw [hp]

theorem partialSource_spec (bs : List Nat) : PartialSource bs (partialSource bs) := by
  unfold partialSource
  cases h : decodeUtf8 bs with
  | none => exact PartialSource.invalid bs ((decodeUtf8_none_iff bs).mp h)
  | some cs =>
    have := (decodeUtf8_iff bs cs).mp h
    subst this
    exact PartialSource.valid cs

theorem partialSource_unique {bs : List Nat} {s : String} (h : PartialSource bs s) :
    s = partialSource bs := by
  cases h with
  | valid cs => simp [partialSource, (decodeUtf8_iff _ cs).mpr rfl]
  | invalid _ hn => rw [partialSource_invalid _ hn]

theorem partialsSource_map (pbs : List (String × List Nat)) :
    PartialsSource pbs (pbs.map fun (k, b) => (k, partialSource b)) := by
  induction pbs with
  | nil => exact PartialsSource.nil
  | cons p t ih =>
    obtain ⟨k, b⟩ := p
    exact PartialsSource.cons k b _ t _ (partialSource_spec b) ih

theorem partialsSource_eq {pbs : List (String × List Nat)} {ps : List (String × String)}
    (h : PartialsSource pbs ps) : ps = pbs.map fun (k, b) => (k, partialSource b) := by
  induction h with
  | nil => rfl
  | cons k b s rest rest' hs _ ih =>
    simp only [List.map_cons, ih, partialSource_unique hs]

/-- 実装の `renderBytes` は、参照仕様 `RenderBytesSpec` とちょうど一致する。 -/
theorem renderBytes_iff (bs : List Nat) (data : Value) (pbs : List (String × List Nat))
    (o : Outcome) : renderBytes bs data pbs = o ↔ RenderBytesSpec bs data pbs o := by
  constructor
  · intro h
    unfold renderBytes at h
    cases hd : decodeUtf8 bs with
    | none =>
      rw [hd] at h
      subst h
      exact RenderBytesSpec.invalid ((decodeUtf8_none_iff bs).mp hd)
    | some cs =>
      rw [hd] at h
      exact RenderBytesSpec.valid cs ((decodeUtf8_iff bs cs).mp hd) _ (partialsSource_map pbs) o
        ((render_iff_I _ _ _ o).mp h)
  · intro h
    cases h with
    | invalid hn => exact renderBytes_invalid bs hn data pbs
    | valid cs hcs ps hps o hr =>
      subst hcs
      rw [renderBytes_valid, ← partialsSource_eq hps]
      exact (render_iff_I _ _ _ o).mpr hr

end Natsuzora
