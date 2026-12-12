import Natsuzora.Contract.Validate
import Natsuzora.Contract.ValidateProofs
import Natsuzora.Spec.ContractValidate

/-! 型参照の到達性の確認（`refsCheck`）が、仕様（`RefsAvailable`）と一致する。

結論は `refsCheck_iff`（`Audit.lean` の検査対象）。`refsGo` の健全性から示す。 -/

namespace Natsuzora.Contract

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

mutual
  theorem reach_of_mem (defs : List (String × Props)) : ∀ t : Ty, ∀ k ∈ t.refs, Reach defs t k
    | .ref j, k, hk => by
      simp only [Ty.refs, List.mem_singleton] at hk
      subst hk; exact .ref _
    | .arr t, k, hk => .arr t k (reach_of_mem defs t k (by simpa [Ty.refs] using hk))
    | .obj ps, k, hk => .obj ps k (reachP_of_mem defs ps k (by simpa [Ty.refs] using hk))
    | .scalar _ _, k, hk => by simp [Ty.refs] at hk

  theorem reachP_of_mem (defs : List (String × Props)) : ∀ ps : Props, ∀ k ∈ ps.refs, ReachProps defs ps k
    | .nil, k, hk => by simp [Props.refs] at hk
    | .cons n t r, k, hk => by
      simp only [Props.refs, List.mem_append] at hk
      rcases hk with h | h
      · exact .head n t r k (reach_of_mem defs t k h)
      · exact .tail n t r k (reachP_of_mem defs r k h)
end

mutual
  theorem reach_in (defs : List (String × Props)) (S : List String)
      (hcl : ∀ j ∈ S, ∀ ps, lookupType j defs = some ps → ∀ i ∈ ps.refs, i ∈ S) :
      ∀ {t : Ty} {k : String}, Reach defs t k → (∀ i ∈ t.refs, i ∈ S) → k ∈ S
    | _, _, .ref k, h => h k (by simp [Ty.refs])
    | _, _, .via j ps k hl hp, h => by
      have hj : j ∈ S := h j (by simp [Ty.refs])
      exact reachP_in defs S hcl hp (fun i hi => hcl j hj ps hl i hi)
    | _, _, .arr t k hr, h => reach_in defs S hcl hr (by simpa [Ty.refs] using h)
    | _, _, .obj ps k hr, h => reachP_in defs S hcl hr (by simpa [Ty.refs] using h)

  theorem reachP_in (defs : List (String × Props)) (S : List String)
      (hcl : ∀ j ∈ S, ∀ ps, lookupType j defs = some ps → ∀ i ∈ ps.refs, i ∈ S) :
      ∀ {ps : Props} {k : String}, ReachProps defs ps k → (∀ i ∈ ps.refs, i ∈ S) → k ∈ S
    | _, _, .head n t r k hr, h => reach_in defs S hcl hr (fun i hi => h i (by simp [Props.refs, hi]))
    | _, _, .tail n t r k hr, h => reachP_in defs S hcl hr (fun i hi => h i (by simp [Props.refs, hi]))
end

mutual
  theorem reach_trans (defs : List (String × Props)) (k : String) (ps : Props)
      (hl : lookupType k defs = some ps) (i : String) (hi : ReachProps defs ps i) :
      ∀ {t : Ty}, Reach defs t k → Reach defs t i
    | _, .ref _ => .via k ps i hl hi
    | _, .via j ps' _ hl' hp' => .via j ps' i hl' (reachP_trans defs _ ps hl i hi hp')
    | _, .arr t _ hr => .arr t i (reach_trans defs k ps hl i hi hr)
    | _, .obj ps' _ hr => .obj ps' i (reachP_trans defs k ps hl i hi hr)

  theorem reachP_trans (defs : List (String × Props)) (k : String) (ps : Props)
      (hl : lookupType k defs = some ps) (i : String) (hi : ReachProps defs ps i) :
      ∀ {ps' : Props}, ReachProps defs ps' k → ReachProps defs ps' i
    | _, .head n t r _ hr => .head n t r i (reach_trans defs k ps hl i hi hr)
    | _, .tail n t r _ hr => .tail n t r i (reachP_trans defs k ps hl i hi hr)
end

theorem cc (k k' : String) (seen : List String) : (k :: seen).contains k' = ((k' == k) || seen.contains k') := by
  unfold List.contains; rw [List.elem_cons]; cases h : (k' == k) <;> simp

theorem pending_mono (k : String) : ∀ (defs : List (String × Props)) (seen : List String),
    pending defs (k :: seen) ≤ pending defs seen
  | [], _ => by simp [pending]
  | (k', ps') :: r, seen => by
    have ih := pending_mono k r seen
    simp only [pending]
    by_cases h1 : seen.contains k' = true
    · have h1' : (k :: seen).contains k' = true := by rw [cc, h1]; simp
      rw [ite_eq_left h1, ite_eq_left h1']; omega
    · by_cases h2 : (k :: seen).contains k' = true
      · rw [ite_eq_right h1, ite_eq_left h2]; omega
      · rw [ite_eq_right h1, ite_eq_right h2]; omega

theorem pending_expand (k : String) (ps : Props) : ∀ (defs : List (String × Props)) (seen : List String),
    lookupType k defs = some ps → seen.contains k = false →
    pending defs (k :: seen) + ps.refs.length + 1 ≤ pending defs seen
  | [], _, h, _ => by simp [lookupType] at h
  | (k', ps') :: r, seen, h, hs => by
    simp only [lookupType] at h
    by_cases hk : (k == k') = true
    · rw [ite_eq_left hk] at h
      cases h
      have e : k = k' := beq_iff_eq.mp hk
      subst e
      have := pending_mono k r seen
      have hc : (k :: seen).contains k = true := by rw [cc]; simp
      simp only [pending]
      rw [ite_eq_left hc, ite_eq_right (by rw [hs]; simp)]
      omega
    · rw [ite_eq_right hk] at h
      have ih := pending_expand k ps r seen h hs
      have hk' : (k' == k) = false := by
        cases hh : (k' == k) with
        | false => rfl
        | true => exact absurd (by simpa using (beq_iff_eq.mp hh).symm) hk
      simp only [pending]
      by_cases h1 : seen.contains k' = true
      · have h1' : (k :: seen).contains k' = true := by rw [cc, h1]; simp
        rw [ite_eq_left h1, ite_eq_left h1']; omega
      · have h1f : seen.contains k' = false := by simpa using h1
        have h2 : ¬ (k :: seen).contains k' = true := by rw [cc, hk', h1f]; simp
        rw [ite_eq_right h1, ite_eq_right h2]; omega

theorem refsGo_not_fuel (defs : List (String × Props)) : ∀ (f : Nat) (seen todo : List String),
    todo.length + pending defs seen + 1 ≤ f → refsGo defs f seen todo ≠ .fuel
  | 0, _, _, h => by omega
  | f + 1, seen, [], _ => by simp [refsGo]
  | f + 1, seen, k :: rest, h => by
    unfold refsGo
    by_cases hs : seen.contains k = true
    · rw [ite_eq_left hs]
      exact refsGo_not_fuel defs f seen rest (by simp at h; omega)
    · rw [ite_eq_right hs]
      cases hl : lookupType k defs with
      | none => simp
      | some ps =>
        simp only []
        have hf : seen.contains k = false := by simpa using hs
        have := pending_expand k ps defs seen hl hf
        exact refsGo_not_fuel defs f (k :: seen) (ps.refs ++ rest) (by
          simp only [List.length_append, List.length_cons] at h ⊢; omega)


theorem contains_iff (seen : List String) (k : String) : seen.contains k = true ↔ k ∈ seen := by simp

theorem refsGo_sound (defs : List (String × Props)) : ∀ (f : Nat) (seen todo : List String) (s : List String),
    refsGo defs f seen todo = .ok s →
    (∀ j ∈ seen, ∃ ps, lookupType j defs = some ps) →
    (∀ j ∈ seen, ∀ ps, lookupType j defs = some ps → ∀ i ∈ ps.refs, i ∈ seen ∨ i ∈ todo) →
    (∀ j ∈ s, ∃ ps, lookupType j defs = some ps) ∧
    (∀ j ∈ s, ∀ ps, lookupType j defs = some ps → ∀ i ∈ ps.refs, i ∈ s) ∧
    (∀ i ∈ todo, i ∈ s) ∧ (∀ i ∈ seen, i ∈ s)
  | 0, seen, todo, s, h, _, _ => by simp [refsGo] at h
  | f + 1, seen, [], s, h, hd, hc => by
    simp only [refsGo] at h
    cases h
    refine ⟨hd, fun j hj ps hl i hi => ?_, by simp, fun i hi => hi⟩
    rcases hc j hj ps hl i hi with h | h
    · exact h
    · cases h
  | f + 1, seen, k :: rest, s, h, hd, hc => by
    unfold refsGo at h
    by_cases hs : seen.contains k = true
    · rw [ite_eq_left hs] at h
      have hks : k ∈ seen := (contains_iff seen k).mp hs
      obtain ⟨a, b, c, d⟩ := refsGo_sound defs f seen rest s h hd (fun j hj ps hl i hi => by
        rcases hc j hj ps hl i hi with h' | h'
        · exact .inl h'
        · rcases List.mem_cons.mp h' with rfl | h''
          · exact .inl hks
          · exact .inr h'')
      refine ⟨a, b, fun i hi => ?_, d⟩
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact d _ hks
      · exact c i hi'
    · rw [ite_eq_right hs] at h
      cases hl : lookupType k defs with
      | none => rw [hl] at h; simp at h
      | some ps =>
        rw [hl] at h
        simp only [] at h
        obtain ⟨a, b, c, d⟩ := refsGo_sound defs f (k :: seen) (ps.refs ++ rest) s h
          (by
            intro j hj
            rcases List.mem_cons.mp hj with rfl | hj'
            · exact ⟨ps, hl⟩
            · exact hd j hj')
          (by
            intro j hj ps' hl' i hi
            rcases List.mem_cons.mp hj with rfl | hj'
            · rw [hl] at hl'
              cases hl'
              exact .inr (List.mem_append.mpr (.inl hi))
            · rcases hc j hj' ps' hl' i hi with h' | h'
              · exact .inl (List.mem_cons_of_mem _ h')
              · rcases List.mem_cons.mp h' with rfl | h''
                · exact .inl (List.mem_cons_self ..)
                · exact .inr (List.mem_append.mpr (.inr h'')))
        refine ⟨a, b, fun i hi => ?_, fun i hi => d i (List.mem_cons_of_mem _ hi)⟩
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact d _ (List.mem_cons_self ..)
        · exact c i (List.mem_append.mpr (.inr hi'))

theorem refsGo_not_bad (defs : List (String × Props)) (root : Props)
    (hr : ∀ k, Reach defs (.obj root) k → ∃ ps, lookupType k defs = some ps) :
    ∀ (f : Nat) (seen todo : List String), (∀ j ∈ todo, Reach defs (.obj root) j) →
      (∀ j ∈ seen, Reach defs (.obj root) j) → refsGo defs f seen todo ≠ .bad
  | 0, seen, todo, _, _ => by simp [refsGo]
  | f + 1, seen, [], _, _ => by simp [refsGo]
  | f + 1, seen, k :: rest, ht, hse => by
    unfold refsGo
    by_cases hs : seen.contains k = true
    · rw [ite_eq_left hs]
      exact refsGo_not_bad defs root hr f seen rest (fun j hj => ht j (List.mem_cons_of_mem _ hj)) hse
    · rw [ite_eq_right hs]
      have hk : Reach defs (.obj root) k := ht k (List.mem_cons_self ..)
      cases hl : lookupType k defs with
      | none =>
        obtain ⟨ps, hps⟩ := hr k hk
        rw [hl] at hps; cases hps
      | some ps =>
        simp only []
        exact refsGo_not_bad defs root hr f (k :: seen) (ps.refs ++ rest)
          (by
            intro j hj
            rcases List.mem_append.mp hj with h' | h'
            · exact reach_trans defs k ps hl j (reachP_of_mem defs ps j h') hk
            · exact ht j (List.mem_cons_of_mem _ h'))
          (by
            intro j hj
            rcases List.mem_cons.mp hj with rfl | hj'
            · exact hk
            · exact hse j hj')

/-- 型参照の到達性の確認は、仕様と一致する。 -/
theorem refsCheck_iff (d : Doc) (g : Target) : (∃ seen, refsCheck d g = some seen) ↔ RefsAvailable d g := by
  unfold refsCheck RefsAvailable
  simp only []
  constructor
  · rintro ⟨seen, h⟩
    cases hres : refsGo (availableTypes d g) (refsFuel (availableTypes d g) (propsOfFields g d.fields)) []
        (propsOfFields g d.fields).refs with
    | ok s =>
      rw [hres] at h
      obtain ⟨a, b, c, _⟩ := refsGo_sound _ _ _ _ s hres (by simp) (by simp)
      intro k hk
      have hks := reach_in (availableTypes d g) s b hk (by
        intro i hi
        exact c i (by simpa [Ty.refs] using hi))
      exact a k hks
    | bad => rw [hres] at h; simp at h
    | fuel => rw [hres] at h; simp at h
  · intro hr
    have h1 := refsGo_not_fuel (availableTypes d g) (refsFuel (availableTypes d g) (propsOfFields g d.fields)) []
      (propsOfFields g d.fields).refs (by simp [refsFuel])
    have h2 := refsGo_not_bad (availableTypes d g) (propsOfFields g d.fields) hr
      (refsFuel (availableTypes d g) (propsOfFields g d.fields)) [] (propsOfFields g d.fields).refs
      (fun j hj => reach_of_mem _ (.obj _) j (by simpa [Ty.refs] using hj)) (by simp)
    cases hres : refsGo (availableTypes d g) (refsFuel (availableTypes d g) (propsOfFields g d.fields)) []
        (propsOfFields g d.fields).refs with
    | ok s => exact ⟨s, by simp [hres]⟩
    | bad => exact absurd hres h2
    | fuel => exact absurd hres h1

/-- 文書の検証は、仕様（`ValidDoc`）と一致する。型参照の確認が通らないときは、位置 `$` の誤り。 -/
theorem validateDoc_correct (d : Doc) (g : Target) (v : Value) :
    (validateDoc d g v = .ok ↔ ValidDoc d g v) ∧
    (∀ q, validateDoc d g v = .error q →
      (¬ RefsAvailable d g ∧ q = "$") ∨
      (RefsAvailable d g ∧ Bad (availableTypes d g) (.obj (propsOfFields g d.fields)) v "$" q)) := by
  by_cases hr : ∃ seen, refsCheck d g = some seen
  · have ha := (refsCheck_iff d g).mp hr
    obtain ⟨h1, h2⟩ := validateDoc_valid d g v hr
    refine ⟨⟨fun h => ⟨ha, h1.mp h⟩, fun h => h1.mpr h.2⟩, fun q h => .inr ⟨ha, h2 q h⟩⟩
  · have ha : ¬ RefsAvailable d g := fun h => hr ((refsCheck_iff d g).mpr h)
    have hn : refsCheck d g = none := by
      cases h : refsCheck d g with
      | none => rfl
      | some s => exact absurd ⟨s, h⟩ hr
    have e : validateDoc d g v = .error "$" := by unfold validateDoc; rw [hn]
    rw [e]
    refine ⟨⟨fun h => (by cases h), fun h => absurd h.1 ha⟩, fun q h => ?_⟩
    cases h
    exact .inl ⟨ha, rfl⟩

end Natsuzora.Contract
