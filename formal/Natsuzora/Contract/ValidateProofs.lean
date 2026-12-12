import Natsuzora.Contract.Validate
import Natsuzora.Spec.ContractValidate

/-! 検証（`Contract/Validate.lean`）が、検証の仕様（`Spec/ContractValidate.lean`）と一致する。

`validate_correct`：値の深さが燃料に収まるとき、`validate` が成功するのは、`Valid` のときだけで、
誤りの位置は、`Bad` が許す位置である。 -/

namespace Natsuzora.Contract

set_option linter.unusedSimpArgs false

theorem assoc_iff (k : String) : ∀ (kvs : List (String × Value)) (v : Value),
    assoc k kvs = some v ↔ Lookup k kvs v := by
  intro kvs
  induction kvs with
  | nil => intro v; simp [assoc]; intro h; cases h
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro v
    by_cases h : k = k'
    · subst h
      simp [assoc]
      constructor
      · intro e; subst e; exact .here _ _ _
      · intro hl
        cases hl with
        | here => rfl
        | there _ _ _ _ hne _ => exact absurd rfl hne
    · simp [assoc, h]
      rw [ih v]
      constructor
      · intro hl; exact .there _ _ _ _ _ h hl
      · intro hl
        cases hl with
        | here => exact absurd rfl h
        | there _ _ _ _ _ hl => exact hl

theorem lookup_det {k : String} {kvs : List (String × Value)} {v w : Value}
    (h1 : Lookup k kvs v) (h2 : Lookup k kvs w) : v = w := by
  have a := (assoc_iff k kvs v).mpr h1
  have b := (assoc_iff k kvs w).mpr h2
  rw [a] at b
  exact Option.some.inj b

theorem assoc_mem (k : String) : ∀ (kvs : List (String × Value)) (v : Value),
    assoc k kvs = some v → (k, v) ∈ kvs := by
  intro kvs
  induction kvs with
  | nil => intro v h; simp [assoc] at h
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro v h
    by_cases e : k = k'
    · subst e; simp [assoc] at h; subst h; simp
    · simp [assoc, e] at h; exact List.mem_cons_of_mem _ (ih v h)

theorem vsizePairs_ge (k : String) (v : Value) : ∀ kvs : List (String × Value), (k, v) ∈ kvs →
    vsize v + 1 ≤ vsizePairs kvs + 1 := by
  intro kvs
  induction kvs with
  | nil => simp
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro h
    rcases List.mem_cons.mp h with e | e
    · injection e with _ e2; subst e2; simp [vsizePairs]
    · have := ih e; simp [vsizePairs]; omega

theorem vsizeList_ge (x : Value) : ∀ xs : List Value, x ∈ xs → vsize x ≤ vsizeList xs := by
  intro xs
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro h
    rcases List.mem_cons.mp h with e | e
    · subst e; simp [vsizeList]
    · have := ih e; simp [vsizeList]; omega

theorem vsize_pos (v : Value) : 1 ≤ vsize v := by
  cases v <;> simp [vsize]

/-- 検証 `rec` が、大きさ `B` 以下の値について、仕様どおりである。 -/
def RecOk (defs : List (String × Props)) (rec : Ty → Value → String → VResult) (B : Nat) : Prop :=
  ∀ t v p, vsize v ≤ B →
    ((rec t v p = .ok ↔ Valid defs t v) ∧ ∀ q, rec t v p = .error q → Bad defs t v p q)

theorem missing_bad (defs : List (String × Props)) (kvs : List (String × Value)) (p : String) :
    ∀ ps : Props, ∀ k, missing ps.names kvs = some k → BadProps defs ps kvs p (p ++ "." ++ k)
  | .nil, k, h => by simp [Props.names, missing] at h
  | .cons n t r, k, h => by
    simp only [Props.names, missing] at h
    by_cases hs : (assoc n kvs).isSome = true
    · rw [ite_eq_left hs] at h
      exact .rest _ _ _ _ _ _ (missing_bad defs kvs p r k h)
    · rw [ite_eq_right hs] at h
      cases h
      refine .missing _ _ _ _ _ ?_
      intro v hl
      have := (assoc_iff n kvs v).mpr hl
      simp [this] at hs

theorem missing_none_lookup : ∀ (ns : List String) (kvs : List (String × Value)),
    missing ns kvs = none → ∀ k ∈ ns, ∃ v, Lookup k kvs v := by
  intro ns kvs
  induction ns with
  | nil => simp
  | cons n r ih =>
    intro h k hk
    simp only [missing] at h
    by_cases hs : (assoc n kvs).isSome = true
    · rcases List.mem_cons.mp hk with rfl | hk
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
        exact ⟨v, (assoc_iff _ _ _).mp hv⟩
      · rw [ite_eq_left hs] at h; exact ih h k hk
    · rw [ite_eq_right hs] at h; cases h

theorem names_mem_of_validProps {defs : List (String × Props)} {kvs : List (String × Value)} :
    ∀ {ps : Props}, ValidProps defs ps kvs → ∀ k ∈ ps.names, ∃ v, Lookup k kvs v
  | _, .nil _ => by simp [Props.names]
  | _, .cons k t r kvs v hl _ hr => by
    intro j hj
    simp only [Props.names] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨v, hl⟩
    · exact names_mem_of_validProps hr j hj


theorem idx_path (p : String) (i : Nat) : p ++ renderIdx i = p ++ "[" ++ toString i ++ "]" := by
  simp [renderIdx, String.append_assoc]

theorem props_correct (defs : List (String × Props)) (rec : Ty → Value → String → VResult) (B : Nat)
    (hrec : RecOk defs rec B) (kvs : List (String × Value)) (p : String)
    (hkvs : ∀ k v, assoc k kvs = some v → vsize v ≤ B) :
    ∀ ps : Props, missing ps.names kvs = none →
      (validateProps rec kvs p ps = .ok ↔ ValidProps defs ps kvs) ∧
      ∀ q, validateProps rec kvs p ps = .error q → BadProps defs ps kvs p q
  | .nil, _ => by
    refine ⟨⟨fun _ => .nil _, fun _ => by simp [validateProps]⟩, fun q h => by simp [validateProps] at h⟩
  | .cons k t r, hm => by
    simp only [Props.names, missing] at hm
    have hs : (assoc k kvs).isSome = true :=
      Decidable.byContradiction fun h => by rw [ite_eq_right h] at hm; cases hm
    rw [ite_eq_left hs] at hm
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨ih1, ih2⟩ := props_correct defs rec B hrec kvs p hkvs r hm
    obtain ⟨hr1, hr2⟩ := hrec t v (p ++ "." ++ k) (hkvs k v hv)
    have hl := (assoc_iff k kvs v).mp hv
    cases hres : rec t v (p ++ "." ++ k) with
    | ok =>
      have hvalid : Valid defs t v := hr1.mp hres
      have e : validateProps rec kvs p (.cons k t r) = validateProps rec kvs p r := by
        simp only [validateProps, hv, hres]
      rw [e]
      refine ⟨⟨fun h => .cons k t r kvs v hl hvalid (ih1.mp h), fun h => ?_⟩,
        fun q h => .rest _ _ _ _ _ _ (ih2 q h)⟩
      cases h with
      | cons _ _ _ _ v' hl' _ hrest =>
        have := lookup_det hl hl'
        subst this
        exact ih1.mpr hrest
    | error q =>
      have e : validateProps rec kvs p (.cons k t r) = .error q := by
        simp only [validateProps, hv, hres]
      rw [e]
      refine ⟨⟨fun h => (by cases h), fun h => ?_⟩, fun q' h => ?_⟩
      · cases h with
        | cons _ _ _ _ v' hl' hv' _ =>
          have := lookup_det hl hl'
          subst this
          have := hr1.mpr hv'
          rw [hres] at this
          cases this
      · cases h
        exact .child k t r kvs v p q hl (hr2 q hres)

theorem items_correct (defs : List (String × Props)) (rec : Ty → Value → String → VResult) (B : Nat)
    (hrec : RecOk defs rec B) (t : Ty) (p : String) :
    ∀ (xs : List Value) (i : Nat), (∀ x ∈ xs, vsize x ≤ B) →
      (validateItems rec t p xs i = .ok ↔ ValidItems defs t xs) ∧
      ∀ q, validateItems rec t p xs i = .error q → BadItems defs t xs i p q
  | [], i, _ => by
    refine ⟨⟨fun _ => .nil _, fun _ => by simp [validateItems]⟩, fun q h => by simp [validateItems] at h⟩
  | x :: xs, i, hx => by
    obtain ⟨ih1, ih2⟩ := items_correct defs rec B hrec t p xs (i + 1) (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    obtain ⟨hr1, hr2⟩ := hrec t x (p ++ "[" ++ toString i ++ "]") (hx x (by simp))
    cases hres : rec t x (p ++ renderIdx i) with
    | ok =>
      rw [idx_path] at hres
      have hvalid : Valid defs t x := hr1.mp hres
      have e : validateItems rec t p (x :: xs) i = validateItems rec t p xs (i + 1) := by
        simp only [validateItems, idx_path, hres]
      rw [e]
      refine ⟨⟨fun h => .cons t x xs hvalid (ih1.mp h), fun h => ?_⟩,
        fun q h => .tail t x xs i p q (ih2 q h)⟩
      cases h with
      | cons _ _ _ _ hrest => exact ih1.mpr hrest
    | error q =>
      rw [idx_path] at hres
      have e : validateItems rec t p (x :: xs) i = .error q := by
        simp only [validateItems, idx_path, hres]
      rw [e]
      refine ⟨⟨fun h => (by cases h), fun h => ?_⟩, fun q' h => ?_⟩
      · cases h with
        | cons _ _ _ hv' _ =>
          have := hr1.mpr hv'
          rw [hres] at this
          cases this
      · cases h
        exact .head t x xs i p q (hr2 q hres)


theorem valid_null_iff (defs : List (String × Props)) (s : Scalar) (m : Modifier) :
    Valid defs (.scalar s m) .null ↔ m = .nullable := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; exact .null s

theorem valid_str_iff (defs : List (String × Props)) (s : Scalar) (m : Modifier) (x : String) :
    Valid defs (.scalar s m) (.str x) ↔ (s = .string ∨ s = .scalar) ∧ (m = .required → x ≠ "") := by
  constructor
  · intro h; cases h with | str _ _ _ h1 h2 => exact ⟨h1, h2⟩
  · intro h; exact .str s m x h.1 h.2

theorem valid_int_iff (defs : List (String × Props)) (s : Scalar) (m : Modifier) (i : Int) :
    Valid defs (.scalar s m) (.int i) ↔ (s = .integer ∨ s = .scalar) ∧ -safeMax ≤ i ∧ i ≤ safeMax := by
  constructor
  · intro h; cases h with | int _ _ _ h1 h2 h3 => exact ⟨h1, h2, h3⟩
  · intro h; exact .int s m i h.1 h.2.1 h.2.2

theorem valid_bool_iff (defs : List (String × Props)) (s : Scalar) (m : Modifier) (b : Bool) :
    Valid defs (.scalar s m) (.bool b) ↔ s = .bool := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; exact .bool m b

theorem scalar_ok_iff (defs : List (String × Props)) (rec : Ty → Value → String → VResult)
    (s : Scalar) (m : Modifier) (v : Value) (p : String) :
    validateStep defs rec (.scalar s m) v p = .ok ↔ Valid defs (.scalar s m) v := by
  cases v with
  | null =>
    rw [valid_null_iff]
    simp only [validateStep]
    cases m <;> simp
  | bool b =>
    rw [valid_bool_iff]
    simp only [validateStep, Scalar.accepts]
    cases s <;> simp
  | int i =>
    rw [valid_int_iff]
    simp only [validateStep, Scalar.accepts]
    cases s <;> simp [safeMax, intMax] <;>
      exact ⟨fun h => ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩,
        fun h => ⟨decide_eq_true h.1, decide_eq_true h.2⟩⟩
  | float =>
    constructor
    · intro h; simp [validateStep, Scalar.accepts] at h
    · intro h; cases h
  | str x =>
    rw [valid_str_iff]
    simp only [validateStep, Scalar.accepts]
    cases s <;> cases m <;> simp
  | arr xs =>
    constructor
    · intro h; simp [validateStep, Scalar.accepts] at h
    · intro h; cases h
  | obj kvs =>
    constructor
    · intro h; simp [validateStep, Scalar.accepts] at h
    · intro h; cases h


theorem missing_none_of_lookup : ∀ (ns : List String) (kvs : List (String × Value)),
    (∀ k ∈ ns, ∃ v, Lookup k kvs v) → missing ns kvs = none := by
  intro ns kvs
  induction ns with
  | nil => intro _; rfl
  | cons n r ih =>
    intro h
    obtain ⟨v, hv⟩ := h n (by simp)
    have hs : (assoc n kvs).isSome = true := by rw [(assoc_iff n kvs v).mpr hv]; rfl
    simp only [missing]
    rw [ite_eq_left hs]
    exact ih fun k hk => h k (List.mem_cons_of_mem _ hk)

theorem obj_correct (defs : List (String × Props)) (rec : Ty → Value → String → VResult) (B : Nat)
    (hrec : RecOk defs rec B) (ps : Props) (v : Value) (p : String) (hv : vsize v ≤ B + 1) :
    (validateObj rec ps v p = .ok ↔ Valid defs (.obj ps) v) ∧
    ∀ q, validateObj rec ps v p = .error q → Bad defs (.obj ps) v p q := by
  cases v with
  | obj kvs =>
    have hkvs : ∀ k v, assoc k kvs = some v → vsize v ≤ B := by
      intro k w hw
      have := vsizePairs_ge k w kvs (assoc_mem k kvs w hw)
      simp [vsize] at hv
      omega
    cases hm : missing ps.names kvs with
    | some k =>
      have e : validateObj rec ps (.obj kvs) p = .error (p ++ "." ++ k) := by
        simp only [validateObj, hm]
      rw [e]
      refine ⟨⟨fun h => (by cases h), fun h => ?_⟩, fun q h => ?_⟩
      · cases h with
        | obj _ _ hp =>
          have := missing_none_of_lookup _ _ (names_mem_of_validProps hp)
          rw [hm] at this
          cases this
      · cases h
        exact .obj ps kvs p _ (missing_bad defs kvs p ps k hm)
    | none =>
      have e : validateObj rec ps (.obj kvs) p = validateProps rec kvs p ps := by
        simp only [validateObj, hm]
      rw [e]
      obtain ⟨h1, h2⟩ := props_correct defs rec B hrec kvs p hkvs ps hm
      refine ⟨⟨fun h => .obj _ _ (h1.mp h), fun h => ?_⟩, fun q h => .obj _ _ _ _ (h2 q h)⟩
      cases h with
      | obj _ _ hp => exact h1.mpr hp
  | null | bool _ | int _ | float | str _ | arr _ =>
    refine ⟨⟨fun h => (by simp [validateObj] at h), fun h => (by cases h)⟩, fun q h => ?_⟩ <;>
    · simp only [validateObj] at h
      cases h
      exact .objNot _ _ _ (by intro kvs e; cases e)

theorem step_correct (defs : List (String × Props)) (rec : Ty → Value → String → VResult) (B : Nat)
    (hrec : RecOk defs rec B) (t : Ty) (v : Value) (p : String) (hv : vsize v ≤ B + 1) :
    (validateStep defs rec t v p = .ok ↔ Valid defs t v) ∧
    ∀ q, validateStep defs rec t v p = .error q → Bad defs t v p q := by
  cases t with
  | scalar s m =>
    refine ⟨scalar_ok_iff defs rec s m v p, fun q h => ?_⟩
    have hn : ¬ Valid defs (.scalar s m) v := fun hh => by
      have := (scalar_ok_iff defs rec s m v p).mpr hh
      rw [this] at h; cases h
    have e : validateStep defs rec (.scalar s m) v p = .error p := by
      cases hres : validateStep defs rec (.scalar s m) v p with
      | ok => exact absurd ((scalar_ok_iff defs rec s m v p).mp hres) hn
      | error q' =>
        have : q' = p := by
          revert hres
          cases v <;> simp only [validateStep] <;> split <;> simp_all <;> intro h <;> cases h <;> rfl
        rw [this]
    rw [e] at h
    cases h
    exact .scalar s m v p hn
  | obj ps => exact obj_correct defs rec B hrec ps v p hv
  | arr t =>
    cases v with
    | arr xs =>
      have hx : ∀ x ∈ xs, vsize x ≤ B := by
        intro x hx
        have := vsizeList_ge x xs hx
        simp [vsize] at hv
        omega
      have e : validateStep defs rec (.arr t) (.arr xs) p = validateItems rec t p xs 0 := by
        simp only [validateStep]
      rw [e]
      obtain ⟨h1, h2⟩ := items_correct defs rec B hrec t p xs 0 hx
      refine ⟨⟨fun h => .arr _ _ (h1.mp h), fun h => ?_⟩, fun q h => .arr _ _ _ _ (h2 q h)⟩
      cases h with
      | arr _ _ hi => exact h1.mpr hi
    | null | bool _ | int _ | float | str _ | obj _ =>
      refine ⟨⟨fun h => (by simp [validateStep] at h), fun h => (by cases h)⟩, fun q h => ?_⟩ <;>
      · simp only [validateStep] at h
        cases h
        exact .arrNot _ _ _ (by intro xs e; cases e)
  | ref k =>
    cases hl : lookupType k defs with
    | none =>
      have e : validateStep defs rec (.ref k) v p = .error p := by simp only [validateStep, hl]
      rw [e]
      refine ⟨⟨fun h => (by cases h), fun h => ?_⟩, fun q h => ?_⟩
      · cases h with
        | ref _ ps _ hl' _ => rw [hl] at hl'; cases hl'
      · cases h
        exact .refMissing k v p hl
    | some ps =>
      have e : validateStep defs rec (.ref k) v p = validateObj rec ps v p := by
        simp only [validateStep, hl]
      rw [e]
      obtain ⟨h1, h2⟩ := obj_correct defs rec B hrec ps v p hv
      refine ⟨⟨fun h => .ref k ps v hl (h1.mp h), fun h => ?_⟩, fun q h => .ref k ps v p q hl (h2 q h)⟩
      cases h with
      | ref _ ps' _ hl' hv' =>
        rw [hl] at hl'
        cases hl'
        exact h1.mpr hv'

/-- 値の大きさが `n` 以下なら、`n + 1` の燃料の検証は、仕様どおりである。 -/
theorem validate_correct (defs : List (String × Props)) :
    ∀ n, RecOk defs (validate defs (n + 1)) n := by
  intro n
  induction n with
  | zero =>
    intro t v p hv
    have := vsize_pos v
    omega
  | succ n ih =>
    intro t v p hv
    exact step_correct defs (validate defs (n + 1)) n ih t v p hv


/-- 検証は、仕様どおりである（型の確認 `refsAvailable` を除く）：`validate` が成功するのは `Valid` のときだけで、
誤りの位置は、`Bad` が許す位置である。 -/
theorem validate_spec (defs : List (String × Props)) (t : Ty) (v : Value) (p : String) :
    (validate defs (vsize v + 1) t v p = .ok ↔ Valid defs t v) ∧
    ∀ q, validate defs (vsize v + 1) t v p = .error q → Bad defs t v p q :=
  validate_correct defs (vsize v) t v p (Nat.le_refl _)

/-- 文書の検証：型の確認 `refsCheck` が通れば、`validateDoc` の結果は、仕様どおりである。 -/
theorem validateDoc_valid (d : Doc) (g : Target) (v : Value) (hr : ∃ seen, refsCheck d g = some seen) :
    (validateDoc d g v = .ok ↔ Valid (availableTypes d g) (.obj (propsOfFields g d.fields)) v) ∧
    ∀ q, validateDoc d g v = .error q →
      Bad (availableTypes d g) (.obj (propsOfFields g d.fields)) v "$" q := by
  obtain ⟨seen, hs⟩ := hr
  have e : validateDoc d g v =
      validate (availableTypes d g) (vsize v + 1 + 1) (.obj (propsOfFields g d.fields)) v "$" := by
    unfold validateDoc
    rw [hs]
  rw [e]
  exact validate_correct (availableTypes d g) (vsize v + 1) _ v "$" (by omega)

end Natsuzora.Contract
