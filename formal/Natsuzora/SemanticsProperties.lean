import Natsuzora.SemanticsProofs

/-! 参照仕様から導く、すべての入力についての性質（`spec/formal.md` の E4）。

`Semantics.lean` の関係と、`SemanticsProofs.lean` の一致（`render_iff`、`renderLevel_iff_eval`）から導く。 -/

namespace Natsuzora

/-! ### 決定性と全域性 -/

/-- `render` の参照仕様は決定的である：同じ入力に、結果は 1 つ。 -/
theorem renderSpec_deterministic {src : String} {data : Value} {ps : List (String × String)}
    {o1 o2 : Outcome} (h1 : RenderSpec src data ps o1) (h2 : RenderSpec src data ps o2) :
    o1 = o2 := by
  rw [← (render_iff src data ps o1).mpr h1, ← (render_iff src data ps o2).mpr h2]

/-- 全域である：どの入力にも、結果がある。 -/
theorem renderSpec_total (src : String) (data : Value) (ps : List (String × String)) :
    ∃ o, RenderSpec src data ps o :=
  ⟨render src data ps, (render_iff src data ps _).mp rfl⟩

/-- 節点の列の評価は、決定的である（燃料が足りる範囲で、実装の関数と一致するため）。 -/
theorem evalNodes_deterministic {ps : List (String × String)} {stack : List String} {env : Env}
    {nodes : List Node} {r1 r2 : Except Error String} (h1 : EvalNodes ps stack env nodes r1)
    (h2 : EvalNodes ps stack env nodes r2) : r1 = r2 := by
  have hf : remaining ps stack < remaining ps stack + 1 := Nat.lt_succ_self _
  rw [← (renderLevel_iff_eval ps _ stack env nodes r1 hf).mpr h1,
    ← (renderLevel_iff_eval ps _ stack env nodes r2 hf).mpr h2]

/-! ### 評価の順序（§6） -/

/-- 先頭の節点がエラーになれば、残りの節点が何であっても、そのエラーが結果になる。 -/
theorem eval_first_error {ps : List (String × String)} {stack : List String} {env : Env}
    {n : Node} {ns : List Node} {e : Error} {r : Except Error String}
    (h : EvalNode ps stack env n (.error e)) (hr : EvalNodes ps stack env (n :: ns) r) :
    r = .error e :=
  evalNodes_deterministic hr (Eval.nodes_cons_head_error _ _ _ _ _ h)

/-! ### エスケープの安全性（XSS 対策）

`unsecure` を使わないテンプレートでは、データの値は、HTML エスケープを通ってしか出力に入らない。
エスケープの出力には、`<`、`>`、`"`、`'` が現れない（`escape_no_special`）ので、出力に現れるこれらの文字は、
必ず、テンプレート（またはパーシャル）のテキストに書かれたものである。 -/

/-- HTML で特別な意味を持つ 4 文字。 -/
def isSpecial (c : Char) : Bool := c == '<' || c == '>' || c == '"' || c == '\''

mutual
  /-- `unsecure` を含まない。 -/
  def NoUnsecureNode : Node → Prop
    | .text _ => True
    | .var _ _ => True
    | .unsecure _ => False
    | .ifN _ t e => NoUnsecureNodes t ∧ NoUnsecureOpt e
    | .unlessN _ body => NoUnsecureNodes body
    | .eachN _ _ body => NoUnsecureNodes body
    | .includeN _ _ => True

  def NoUnsecureNodes : List Node → Prop
    | [] => True
    | n :: ns => NoUnsecureNode n ∧ NoUnsecureNodes ns

  def NoUnsecureOpt : Option (List Node) → Prop
    | none => True
    | some b => NoUnsecureNodes b
end

mutual
  /-- テンプレートに書かれたテキストの文字（`include` の先のパーシャルは含まない）。 -/
  def textCharsNode : Node → List Char
    | .text s => s.toList
    | .var _ _ => []
    | .unsecure _ => []
    | .ifN _ t e => textCharsNodes t ++ textCharsOpt e
    | .unlessN _ body => textCharsNodes body
    | .eachN _ _ body => textCharsNodes body
    | .includeN _ _ => []

  def textCharsNodes : List Node → List Char
    | [] => []
    | n :: ns => textCharsNode n ++ textCharsNodes ns

  def textCharsOpt : Option (List Node) → List Char
    | none => []
    | some b => textCharsNodes b
end

def JSafe : Judge → Prop
  | .node n => NoUnsecureNode n
  | .nodes ns => NoUnsecureNodes ns
  | .each _ body _ => NoUnsecureNodes body

def JChars : Judge → List Char
  | .node n => textCharsNode n
  | .nodes ns => textCharsNodes ns
  | .each _ body _ => textCharsNodes body

/-- パーシャルに書かれたテキストの文字：読み込めるパーシャルの本体のテキストの文字。 -/
def PartialChars (ps : List (String × String)) (c : Char) : Prop :=
  ∃ k src body, (k, src) ∈ ps ∧ Loads src body ∧ c ∈ textCharsNodes body

/-- どのパーシャルも、`unsecure` を含まない。 -/
def PartialsSafe (ps : List (String × String)) : Prop :=
  ∀ k src body, (k, src) ∈ ps → Loads src body → NoUnsecureNodes body

theorem lookup_mem_pair (ps : List (String × String)) (k v : String) (h : ps.lookup k = some v) :
    (k, v) ∈ ps := by
  induction ps with
  | nil => simp [List.lookup] at h
  | cons kv t ih =>
    obtain ⟨a, b⟩ := kv
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      subst h
      have : k = a := by simpa using hk
      subst this
      simp
    · exact List.mem_cons_of_mem _ (ih h)

/-- エスケープの安全性：`unsecure` を使わなければ、出力に現れる `<`、`>`、`"`、`'` は、
テンプレートかパーシャルのテキストに書かれたものである。データの値からは、入らない。 -/
theorem xss_safe (ps : List (String × String)) (hps : PartialsSafe ps)
    {stack : List String} {env : Env} {j : Judge} {r : Except Error String}
    (h : Eval ps stack env j r) :
    JSafe j → ∀ out, r = .ok out → ∀ c ∈ out.toList, isSpecial c = true →
      c ∈ JChars j ∨ PartialChars ps c := by
  induction h with
  | text _ _ s =>
    intro _ out hr c hc _
    cases hr
    exact Or.inl (by simpa [JChars, textCharsNode] using hc)
  | var_unresolved => intro _ out hr; cases hr
  | var_ok _ _ _ _ _ s _ _ =>
    intro _ out hr c hc hsp
    cases hr
    have := escape_no_special s c hc
    simp only [isSpecial, Bool.or_eq_true, beq_iff_eq] at hsp
    rcases hsp with ((h1 | h1) | h1) | h1 <;> subst h1 <;> simp_all
  | var_stringify_error => intro _ out hr; cases hr
  | unsecure_unresolved => intro _ out hr; cases hr
  | unsecure_ok => intro hs; exact absurd hs (by simp [JSafe, NoUnsecureNode])
  | unsecure_stringify_error => intro _ out hr; cases hr
  | if_unresolved => intro _ out hr; cases hr
  | if_then _ _ _ t b _ _ _ _ _ ih =>
    intro hs out hr c hc hsp
    have hs' : NoUnsecureNodes t := by
      simp only [JSafe, NoUnsecureNode] at hs
      exact hs.1
    rcases ih hs' out hr c hc hsp with h | h
    · refine Or.inl ?_
      simp only [JChars, textCharsNode, List.mem_append]
      exact Or.inl h
    · exact Or.inr h
  | if_else _ _ _ t b _ _ _ _ _ ih =>
    intro hs out hr c hc hsp
    have hs' : NoUnsecureNodes b := by
      simp only [JSafe, NoUnsecureNode, NoUnsecureOpt] at hs
      exact hs.2
    rcases ih hs' out hr c hc hsp with h | h
    · refine Or.inl ?_
      simp only [JChars, textCharsNode, textCharsOpt, List.mem_append]
      exact Or.inr h
    · exact Or.inr h
  | if_empty =>
    intro _ out hr c hc _
    cases hr
    simp at hc
  | unless_unresolved => intro _ out hr; cases hr
  | unless_skip =>
    intro _ out hr c hc _
    cases hr
    simp at hc
  | unless_body _ _ _ body _ _ _ _ _ ih =>
    intro hs out hr c hc hsp
    rcases ih hs out hr c hc hsp with h | h
    · exact Or.inl (by simpa [JChars, textCharsNode] using h)
    · exact Or.inr h
  | each_unresolved => intro _ out hr; cases hr
  | each_not_array => intro _ out hr; cases hr
  | each_items _ _ _ name body items _ _ _ ih =>
    intro hs out hr c hc hsp
    rcases ih hs out hr c hc hsp with h | h
    · exact Or.inl (by simpa [JChars, textCharsNode] using h)
    · exact Or.inr h
  | include_cycle => intro _ out hr; cases hr
  | include_missing => intro _ out hr; cases hr
  | include_syntax => intro _ out hr; cases hr
  | include_args_error => intro _ out hr; cases hr
  | include_ok stack env name args src body bound r hc hl hb ha hr' ih =>
    intro _ out hr c hc' hsp
    have hsafe := hps name src body (lookup_mem_pair ps name src hl) hb
    rcases ih hsafe out hr c hc' hsp with h | h
    · exact Or.inr ⟨name, src, body, lookup_mem_pair ps name src hl, hb, h⟩
    · exact Or.inr h
  | nodes_nil =>
    intro _ out hr c hc _
    cases hr
    simp at hc
  | nodes_cons_ok _ _ n ns a b _ _ ih1 ih2 =>
    intro hs out hr c hc hsp
    cases hr
    simp only [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · rcases ih1 hs.1 a rfl c hc hsp with h | h
      · exact Or.inl (by simp [JChars, textCharsNodes]; exact Or.inl (by simpa [JChars] using h))
      · exact Or.inr h
    · rcases ih2 hs.2 b rfl c hc hsp with h | h
      · exact Or.inl (by simp [JChars, textCharsNodes]; exact Or.inr (by simpa [JChars] using h))
      · exact Or.inr h
  | nodes_cons_head_error => intro _ out hr; cases hr
  | nodes_cons_tail_error => intro _ out hr; cases hr
  | each_nil =>
    intro _ out hr c hc _
    cases hr
    simp at hc
  | each_shadow => intro _ out hr; cases hr
  | each_cons_ok _ _ name body it its a b _ _ _ ih1 ih2 =>
    intro hs out hr c hc hsp
    cases hr
    simp only [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · rcases ih1 hs a rfl c hc hsp with h | h
      · exact Or.inl (by simpa [JChars] using h)
      · exact Or.inr h
    · rcases ih2 hs b rfl c hc hsp with h | h
      · exact Or.inl (by simpa [JChars] using h)
      · exact Or.inr h
  | each_cons_head_error => intro _ out hr; cases hr
  | each_cons_tail_error => intro _ out hr; cases hr

end Natsuzora
