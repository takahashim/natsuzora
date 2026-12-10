import Natsuzora.RenderExamples

/-! `spec.md` の正例・誤例（`SpecAccepts.lean`）を、`Accepts` についての主張にするための補題。 -/

namespace Natsuzora

/-- 字句解析と構文解析が成功するなら、入力は字句規則と文法に合う。 -/
theorem accepts_of_front {src : String} (h : (frontEnd src).isSome = true) : Accepts src := by
  unfold frontEnd at h
  cases ht : tokenize src with
  | error e => rw [ht] at h; simp at h
  | ok toks =>
    rw [ht] at h
    cases hp : parse (applyTrim toks) with
    | none => simp [hp] at h
    | some nodes => exact (accepts_iff src).mpr ⟨toks, nodes, ht, hp⟩

/-- 字句解析か構文解析が失敗するなら、入力は字句規則と文法に合わない。 -/
theorem not_accepts_of_front {src : String} (h : (frontEnd src).isSome = false) : ¬ Accepts src := by
  intro hacc
  obtain ⟨toks, nodes, ht, hp⟩ := (accepts_iff src).mp hacc
  unfold frontEnd at h
  rw [ht] at h
  simp [hp] at h

end Natsuzora
