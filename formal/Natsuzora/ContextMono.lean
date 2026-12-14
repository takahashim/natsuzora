import Natsuzora.Independent

/-! 方針を締めたときの単調性（§4.7.7）。許すスキームを減らしても、成功していた描画は、同じ出力で成功する。

属性の分類の一覧（禁止、CSS、URL）を締めたときは、この性質は成り立たない：URL に分類した属性を禁止すると、その値の中
のテンプレートのテキストは、URL の値の位置を追われなくなり、`&` を含むテキスト（`href="x&amp;y"`）が、かえって
通るようになる（変数展開は、どちらでも拒まれる）。ここで示すのは、分類を変えずに、許すスキームだけを減らす場合。 -/

namespace Natsuzora

/-- `P'` は、`P` と同じ分類で、許すスキームが `P` の部分集合。 -/
def NarrowSchemes (P' P : Policy) : Prop :=
  P'.forbiddenAttrs = P.forbiddenAttrs ∧ P'.forbiddenPrefixes = P.forbiddenPrefixes ∧
  P'.forbiddenElemAttrs = P.forbiddenElemAttrs ∧ P'.cssAttrs = P.cssAttrs ∧ P'.urlAttrs = P.urlAttrs ∧
  P'.urlParts = P.urlParts ∧ ∀ a ∈ P'.schemes, a ∈ P.schemes

theorem attrKind_narrow {P' P : Policy} (h : NarrowSchemes P' P) (e n : List Char) :
    attrKind P' e n = attrKind P e n := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := h
  simp only [attrKind, h1, h2, h3, h4, h5, h6]

theorem tagStep_narrow {P' P : Policy} (h : NarrowSchemes P' P) : tagStep P' = tagStep P := by
  funext name isEnd pos c
  cases pos <;> simp [tagStep, attrKind_narrow h]

theorem htmlStep_narrow {P' P : Policy} (h : NarrowSchemes P' P) : htmlStep P' = htmlStep P := by
  funext st c
  cases st <;> simp [htmlStep, tagStep_narrow h]

theorem htmlFeed_narrow {P' P : Policy} (h : NarrowSchemes P' P) (st : Html) (s : String) :
    htmlFeed P' st s = htmlFeed P st s := by
  simp [htmlFeed, htmlStep_narrow h]

mutual
  theorem analyzeNode_narrow {P' P : Policy} (h : NarrowSchemes P' P) :
      ∀ (st : Html) (n : Node), analyzeNode P' st n = analyzeNode P st n
    | st, .text s => by unfold analyzeNode; rw [htmlFeed_narrow h]
    | st, .var _ _ => by simp [analyzeNode]
    | st, .unsecure _ => by simp [analyzeNode]
    | st, .ifN _ t e => by
      cases e with
      | none =>
        unfold analyzeNode
        rw [analyzeNodes_narrow h st t]
      | some b =>
        unfold analyzeNode
        dsimp only
        rw [analyzeNodes_narrow h st t, analyzeNodes_narrow h st b]
    | st, .unlessN _ body => by
      unfold analyzeNode
      rw [analyzeNodes_narrow h st body]
    | st, .eachN _ _ body => by
      unfold analyzeNode
      rw [analyzeNodes_narrow h st body]
      cases hA : analyzeNodes P st body with
      | none => rfl
      | some a =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases hS : joinHtml st a with
        | none => rfl
        | some s1 =>
          simp only [Option.bind_some]
          rw [analyzeNodes_narrow h s1 body]
    | st, .includeN _ _ => by simp [analyzeNode]

  theorem analyzeNodes_narrow {P' P : Policy} (h : NarrowSchemes P' P) :
      ∀ (st : Html) (ns : List Node), analyzeNodes P' st ns = analyzeNodes P st ns
    | st, [] => by simp [analyzeNodes]
    | st, n :: ns => by
      unfold analyzeNodes
      rw [analyzeNode_narrow h st n]
      cases hn : analyzeNode P st n with
      | none => rfl
      | some m =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        exact analyzeNodes_narrow h m ns
end

theorem schemeOk_narrow {P' P : Policy} (h : NarrowSchemes P' P) {sch : List Char}
    (hs : schemeOk P' sch = true) : schemeOk P sch = true := by
  obtain ⟨_, _, _, _, _, _, h7⟩ := h
  simp only [schemeOk, Bool.and_eq_true] at hs ⊢
  refine ⟨hs.1, ?_⟩
  have := hs.2
  simp only [inNames, List.any_eq_true] at this ⊢
  obtain ⟨a, ha, hb⟩ := this
  exact ⟨a, h7 a ha, hb⟩

theorem urlOk_narrow {P' P : Policy} (h : NarrowSchemes P' P) {pre : Option (List Char)} {s : String}
    (hu : urlOk P' pre s = true) : urlOk P pre s = true := by
  cases pre with
  | none => simpa [urlOk] using hu
  | some p =>
    unfold urlOk at hu ⊢
    simp only at hu ⊢
    split at hu
    · exact schemeOk_narrow h hu
    · rfl

theorem varOk_narrow {P' P : Policy} (h : NarrowSchemes P' P) {st : Html} {s : String}
    (hv : varOk P' st s = true) : varOk P st s = true := by
  unfold varOk at hv ⊢
  split at hv <;> first | exact urlOk_narrow h hv | exact hv

theorem afterNode_narrow {P' P : Policy} (h : NarrowSchemes P' P) (st : Html) (n : Node) :
    afterNode P' st n = afterNode P st n := by
  simp [afterNode, analyzeNode_narrow h]

theorem eachEntry_narrow {P' P : Policy} (h : NarrowSchemes P' P) (st : Html) (body : List Node) :
    eachEntry P' st body = eachEntry P st body := by
  simp [eachEntry, analyzeNodes_narrow h]

theorem partialOk_narrow {P' P : Policy} (h : NarrowSchemes P' P) (body : List Node) :
    partialOk P' body = partialOk P body := by
  simp [partialOk, analyzeNodes_narrow h]

/-- 許すスキームを減らした方針で成功する評価は、元の方針でも、同じ出力で成功する。 -/
theorem eval_narrow {P' P : Policy} (hn : NarrowSchemes P' P) (ps : List (String × String))
    {stack : List String} {env : Env} {st : Html} {j : Judge} {r : Except Error String}
    (he : EvalF P' ps stack env st j r) :
    ∀ out, r = .ok out → EvalF P ps stack env st j (.ok out) := by
  induction he with
  | text => intro out hr; cases hr; exact EvalF.text
  | var_unresolved => intro out hr; cases hr
  | var_ok h hs hp hc => intro out hr; cases hr; exact EvalF.var_ok h hs hp (varOk_narrow hn hc)
  | var_context => intro out hr; cases hr
  | var_stringify_error => intro out hr; cases hr
  | unsecure_unresolved => intro out hr; cases hr
  | unsecure_ok h hs => intro out hr; cases hr; exact EvalF.unsecure_ok h hs
  | unsecure_stringify_error => intro out hr; cases hr
  | if_unresolved => intro out hr; cases hr
  | if_then h ht _ ih => intro out hr; exact EvalF.if_then h ht (ih out hr)
  | if_else h ht _ ih => intro out hr; exact EvalF.if_else h ht (ih out hr)
  | if_empty h ht => intro out hr; cases hr; exact EvalF.if_empty h ht
  | unless_unresolved => intro out hr; cases hr
  | unless_skip h ht => intro out hr; cases hr; exact EvalF.unless_skip h ht
  | unless_body h ht _ ih => intro out hr; exact EvalF.unless_body h ht (ih out hr)
  | each_unresolved => intro out hr; cases hr
  | each_not_array => intro out hr; cases hr
  | each_items h _ ih =>
    intro out hr
    have := ih out hr
    rw [eachEntry_narrow hn] at this
    exact EvalF.each_items h this
  | include_cycle => intro out hr; cases hr
  | include_missing => intro out hr; cases hr
  | include_syntax => intro out hr; cases hr
  | include_args_error => intro out hr; cases hr
  | include_context => intro out hr; cases hr
  | include_ok hc hl hb hk ha _ ih =>
    intro out hr
    exact EvalF.include_ok hc hl hb (by rw [← partialOk_narrow hn]; exact hk) ha (ih out hr)
  | nodes_nil => intro out hr; cases hr; exact EvalF.nodes_nil
  | nodes_cons_ok _ _ ih1 ih2 =>
    intro out hr
    cases hr
    have h2 := ih2 _ rfl
    rw [afterNode_narrow hn] at h2
    exact EvalF.nodes_cons_ok (ih1 _ rfl) h2
  | nodes_cons_head_error => intro out hr; cases hr
  | nodes_cons_tail_error => intro out hr; cases hr
  | each_nil => intro out hr; cases hr; exact EvalF.each_nil
  | each_shadow => intro out hr; cases hr
  | each_cons_ok hb _ _ ih1 ih2 =>
    intro out hr
    cases hr
    exact EvalF.each_cons_ok hb (ih1 _ rfl) (ih2 _ rfl)
  | each_cons_head_error => intro out hr; cases hr
  | each_cons_tail_error => intro out hr; cases hr

/-- 許すスキームを減らした方針で、描画が成功すれば、元の方針でも、同じ出力で成功する。 -/
theorem render_narrow {P' P : Policy} (hn : NarrowSchemes P' P) {src : String} {data : Value}
    {ps : List (String × String)} {out : String} (h : render src data ps P' = .ok out) :
    render src data ps P = .ok out := by
  have hspec := (render_iff_I src data ps P' (.ok out)).mp h
  generalize ho : Outcome.ok out = o at hspec
  cases hspec with
  | reject => cases ho
  | context => cases ho
  | bad_data => cases ho
  | run nodes kvs r hl hk hd hv he =>
    cases r with
    | error _ => cases ho
    | ok o' =>
      simp only [toOutcome, Outcome.ok.injEq] at ho
      subst ho
      rw [render_iff_I]
      have hk' : (analyzeNodes P .data nodes).isSome := by rw [← analyzeNodes_narrow hn]; exact hk
      exact RenderSpec.run nodes kvs (.ok out) hl hk' hd hv
        (eval_forward (eval_narrow hn ps (eval_backward he) out rfl))

end Natsuzora
