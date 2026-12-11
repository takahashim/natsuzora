import Natsuzora.Contract.Parse
import Natsuzora.Spec.ContractParse

namespace Natsuzora.Contract

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

theorem lineEnd_sound (ts r : List Tok) (h : lineEnd ts = some r) : ∃ le, ts = le ++ r ∧ LineEnd le := by
  unfold lineEnd at h
  split at h
  · cases h; exact ⟨[.newline], rfl, .nl⟩
  · cases h; exact ⟨[.comment, .newline], rfl, .cm⟩
  · cases h

theorem lineEnd_complete (le r : List Tok) (h : LineEnd le) : lineEnd (le ++ r) = some r := by
  cases h <;> rfl

theorem builtin_sound (n : String) (s : Scalar) (h : builtinOf n = some s) : Builtin n s := by
  unfold builtinOf at h
  split at h <;> first | (cases h; subst_vars; constructor) | cases h

theorem modifier_sound (r r' : List Tok) (m : Modifier) (h : parseModifier r = (m, r')) :
    ∃ mt, r = mt ++ r' ∧ ModToks mt m := by
  unfold parseModifier at h
  split at h
  · cases h; exact ⟨[.question], rfl, .nullable⟩
  · cases h; exact ⟨[.excl], rfl, .required⟩
  · cases h; exact ⟨[], rfl, .none⟩

theorem scalar_sound (ts r : List Tok) (t : Ty) (h : parseScalar ts = some (t, r)) :
    ∃ pre, ts = pre ++ r ∧ ScalarP pre t := by
  unfold parseScalar at h
  split at h
  · rename_i n r0
    split at h
    · rename_i sc hb
      cases h
      obtain ⟨mt, e, hm⟩ := modifier_sound r0 _ _ rfl
      exact ⟨.ident n :: mt, by simp only [List.cons_append]; congr 1, .mk n sc mt _ (builtin_sound n sc hb) hm⟩
    · cases h
  · cases h

theorem markerOf_sound (ts : List Tok) (m : Option Marker) (ts1 : List Tok) (h : markerOf ts = (m, ts1)) :
    ts = markToks m ++ ts1 := by
  unfold markerOf at h
  split at h <;> (cases h; rfl)

theorem foldEntries_sound : ∀ (es : List Entry) (c x : Props), foldEntries es = some (c, x) → Fold es c x
  | [], c, x, h => by simp [foldEntries] at h; obtain ⟨rfl, rfl⟩ := h; exact .nil
  | (m, n, a, b) :: es, c, x, h => by
    unfold foldEntries at h
    by_cases hd : es.any (·.2.1 == n) = true
    · rw [if_pos hd] at h; cases h
    · rw [if_neg hd] at h
      cases hf : foldEntries es with
      | none => rw [hf] at h; cases h
      | some cx =>
        obtain ⟨c', x'⟩ := cx
        rw [hf] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hn : n ∉ es.map (·.2.1) := by
          intro hm
          apply hd
          simp only [List.any_eq_true, beq_iff_eq]
          obtain ⟨e', he', hen⟩ := List.mem_map.mp hm
          exact ⟨e', he', hen⟩
        simpa using Fold.cons m n a b es c' x' (foldEntries_sound es c' x' hf) hn


/-- 燃料 `n` の関数が、すべて、仕様に対して健全である。 -/
def SoundAll (n : Nat) : Prop :=
  (∀ ts c x r, typePair n ts = some ((c, x), r) → ∃ pre, ts = pre ++ r ∧ TypeP pre c x) ∧
  (∀ m ts c x r, fieldTypes n m ts = some ((c, x), r) →
    ∃ pre, ts = pre ++ r ∧ ∀ nm, FieldP (markToks m ++ .ident nm :: pre) (m, nm, c, x)) ∧
  (∀ ts c x r, bracedBody n ts = some ((c, x), r) → ∃ pre es, ts = pre ++ r ∧ BlockP pre es ∧ Fold es c x) ∧
  (∀ ts e r, field n ts = some (e, r) → ∃ pre, ts = pre ++ r ∧ FieldP pre e) ∧
  (∀ ts es r, lines n ts = some (es, r) → ∃ pre, ts = pre ++ r ∧ LinesP pre es)

theorem sound_zero : SoundAll 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ts c x r h; simp [typePair] at h
  · intro m ts c x r h; simp [fieldTypes] at h
  · intro ts c x r h; simp [bracedBody] at h
  · intro ts e r h; simp [field] at h
  · intro ts es r h; simp [lines] at h

theorem typePair_sound_step (n : Nat) (ih : SoundAll n) :
    ∀ ts c x r, typePair (n + 1) ts = some ((c, x), r) → ∃ pre, ts = pre ++ r ∧ TypeP pre c x := by
  intro ts c x r h
  obtain ⟨_, _, hb, _, _⟩ := ih
  unfold typePair at h
  split at h
  · split at h
    · split at h
      · split at h
        · rename_i c1 x1 r1 hbb
          cases h
          obtain ⟨pre, es, e1, hblk, hf⟩ := hb _ _ _ _ hbb
          exact ⟨.lbracket :: .rbracket :: pre, by rw [e1]; rfl, .arrBlock pre es _ _ hblk hf⟩
        · cases h
      · cases h
        exact ⟨[.lbracket, .rbracket, .typeName _], rfl, .arrRef _⟩
      · split at h
        · rename_i t0 r0 hs
          cases h
          obtain ⟨pre, e1, hp⟩ := scalar_sound _ _ _ hs
          exact ⟨.lbracket :: .rbracket :: pre, by rw [e1]; rfl, .arrScalar pre _ hp⟩
        · cases h
    · cases h
  · cases h
    exact ⟨[.typeName _], rfl, .ref _⟩
  · split at h
    · rename_i t0 r0 hs
      cases h
      obtain ⟨pre, e1, hp⟩ := scalar_sound _ _ _ hs
      exact ⟨pre, e1, .scalar pre _ hp⟩
    · cases h


theorem fieldTypes_sound_step (n : Nat) (ih : SoundAll n) :
    ∀ m ts c x r, fieldTypes (n + 1) m ts = some ((c, x), r) →
      ∃ pre, ts = pre ++ r ∧ ∀ nm, FieldP (markToks m ++ .ident nm :: pre) (m, nm, c, x) := by
  intro m ts c x r h
  obtain ⟨htp, _, hb, _, _⟩ := ih
  unfold fieldTypes at h
  split at h
  · rename_i ts1
    split at h
    · cases h
    · rename_i c1 x1 r1 hty
      obtain ⟨pre1, e1, hT1⟩ := htp _ _ _ _ hty
      split at h
      · rename_i r1' hr
        by_cases hm : m = some .changed
        · subst hm
          simp only [beq_self_eq_true, if_true] at h
          split at h
          · rename_i x2 x3 r2 hty2
            cases h
            obtain ⟨pre2, e2, hT2⟩ := htp _ _ _ _ hty2
            refine ⟨.colon :: (pre1 ++ .arrow :: pre2), ?_, fun nm => ?_⟩
            · rw [e1, e2]; simp
            · exact .change nm pre1 pre2 _ _ _ _ hT1 hT2
          · cases h
        · have : (m == some Marker.changed) = false := by simpa using hm
          rw [this] at h
          simp at h
      · by_cases hm : m = some .changed
        · subst hm; simp at h
        · have : (m == some Marker.changed) = false := by simpa using hm
          rw [this] at h
          simp only [Bool.false_eq_true, if_false] at h
          cases h
          exact ⟨.colon :: pre1, by rw [e1]; rfl, fun nm => .typ m nm pre1 _ _ hm hT1⟩
  · rename_i ts1
    by_cases hm : m = some .changed
    · subst hm; simp at h
    · have : (m == some Marker.changed) = false := by simpa using hm
      rw [this] at h
      simp only [Bool.false_eq_true, if_false] at h
      split at h
      · rename_i c1 x1 r1 hbb
        cases h
        obtain ⟨pre, es, e1, hblk, hf⟩ := hb _ _ _ _ hbb
        exact ⟨pre, e1, fun nm => .block m nm pre es _ _ hm hblk hf⟩
      · cases h
  · cases h

theorem bracedBody_sound_step (n : Nat) (ih : SoundAll n) :
    ∀ ts c x r, bracedBody (n + 1) ts = some ((c, x), r) →
      ∃ pre es, ts = pre ++ r ∧ BlockP pre es ∧ Fold es c x := by
  intro ts c x r h
  obtain ⟨_, _, _, _, hl⟩ := ih
  unfold bracedBody at h
  split at h
  · rename_i ts1
    split at h
    · rename_i r0
      cases h
      exact ⟨[.lbrace, .rbrace], [], rfl, .empty, .nil⟩
    · split at h
      · cases h
      · rename_i ts2 hle
        split at h
        · rename_i es r0 hli
          split at h
          · rename_i cx hfe
            cases h
            obtain ⟨le, e1, hle'⟩ := lineEnd_sound _ _ hle
            obtain ⟨pre, e2, hL⟩ := hl _ _ _ hli
            exact ⟨.lbrace :: le ++ pre ++ [.rbrace], es, by rw [e1, e2]; simp, .body le pre es hle' hL,
              foldEntries_sound es _ _ hfe⟩
          · cases h
        · cases h
  · cases h

theorem field_sound_step (n : Nat) (ih : SoundAll n) :
    ∀ ts e r, field (n + 1) ts = some (e, r) → ∃ pre, ts = pre ++ r ∧ FieldP pre e := by
  intro ts e r h
  obtain ⟨_, hft, _, _, _⟩ := ih
  unfold field at h
  generalize hmk : markerOf ts = mk at h
  obtain ⟨m, ts1⟩ := mk
  simp only at h
  split at h
  · rename_i nm ts2
    split at h
    · rename_i c x r0 hfty
      cases h
      obtain ⟨pre, e1, hF⟩ := hft _ _ _ _ _ hfty
      have e0 := markerOf_sound _ _ _ hmk
      refine ⟨markToks m ++ .ident nm :: pre, ?_, hF nm⟩
      rw [e0, e1]; simp
    · cases h
  · cases h

theorem lines_sound_step (n : Nat) (ih : SoundAll n) :
    ∀ ts es r, lines (n + 1) ts = some (es, r) → ∃ pre, ts = pre ++ r ∧ LinesP pre es := by
  intro ts es r h
  obtain ⟨_, _, _, hf, hl⟩ := ih
  unfold lines at h
  split at h
  · rename_i r0 hle
    obtain ⟨le, e1, hle'⟩ := lineEnd_sound _ _ hle
    obtain ⟨pre, e2, hL⟩ := hl _ _ _ h
    exact ⟨le ++ pre, by rw [e1, e2]; simp, .blank le pre es hle' hL⟩
  · rename_i hle
    split at h
    all_goals first
      | (split at h
         · cases h
         · rename_i e0 r0 hfld
           obtain ⟨f, e1, hF⟩ := hf _ _ _ hfld
           split at h
           · rename_i r' hle2
             split at h
             · rename_i es0 r'' hli
               cases h
               obtain ⟨le, e3, hle'⟩ := lineEnd_sound _ _ hle2
               obtain ⟨pre, e2, hL⟩ := hl _ _ _ hli
               exact ⟨f ++ le ++ pre, by rw [e1, e3, e2]; simp, .field f le pre _ _ hF hle' hL⟩
             · cases h
           · cases h
             exact ⟨[], rfl, .nil⟩)
      | (cases h
         exact ⟨[], rfl, .nil⟩)

theorem sound_all : ∀ n, SoundAll n := by
  intro n
  induction n with
  | zero => exact sound_zero
  | succ n ih =>
    exact ⟨typePair_sound_step n ih, fieldTypes_sound_step n ih, bracedBody_sound_step n ih,
      field_sound_step n ih, lines_sound_step n ih⟩

end Natsuzora.Contract
