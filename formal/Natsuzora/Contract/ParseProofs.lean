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


/-- 型の直後に来てよいトークン：行末、ファイルの終わり、矢印。 -/
def FollowT (r : List Tok) : Prop :=
  r = [] ∨ (∃ r', r = .newline :: r') ∨ (∃ r', r = .comment :: r') ∨ (∃ r', r = .arrow :: r')

/-- フィールドの直後に来てよいトークン：行末か、ファイルの終わり。 -/
def FollowF (r : List Tok) : Prop :=
  r = [] ∨ (∃ r', r = .newline :: r') ∨ (∃ r', r = .comment :: r')

theorem FollowF.toT {r : List Tok} (h : FollowF r) : FollowT r := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

theorem builtin_complete (n : String) (s : Scalar) (h : Builtin n s) : builtinOf n = some s := by
  cases h <;> rfl

theorem modifier_complete (mt r : List Tok) (m : Modifier) (hm : ModToks mt m) (hr : FollowT r) :
    parseModifier (mt ++ r) = (m, r) := by
  cases hm with
  | none =>
    rcases hr with rfl | ⟨r', rfl⟩ | ⟨r', rfl⟩ | ⟨r', rfl⟩ <;> rfl
  | nullable => rfl
  | required => rfl

theorem scalar_complete (pre r : List Tok) (t : Ty) (h : ScalarP pre t) (hr : FollowT r) :
    parseScalar (pre ++ r) = some (t, r) := by
  cases h with
  | mk n s mt m hb hm =>
    have := modifier_complete mt r m hm hr
    simp only [List.cons_append, parseScalar, builtin_complete n s hb, this]

theorem markerOf_mark (m : Option Marker) (n : String) (ts : List Tok) :
    markerOf (markToks m ++ .ident n :: ts) = (m, .ident n :: ts) := by
  cases m with
  | none => rfl
  | some m => cases m <;> rfl

theorem foldEntries_complete : ∀ (es : List Entry) (c x : Props), Fold es c x → foldEntries es = some (c, x)
  | _, _, _, .nil => rfl
  | _, _, _, .cons m n a b es c x hf hn => by
    unfold foldEntries
    have hd : ¬ (es.any (·.2.1 == n) = true) := by
      intro h
      simp only [List.any_eq_true, beq_iff_eq] at h
      obtain ⟨e, he, hen⟩ := h
      exact hn (List.mem_map.mpr ⟨e, he, hen⟩)
    rw [if_neg hd, foldEntries_complete es c x hf]
    simp


/-- `lines` が止まる位置：ファイルの終わり、コメントだけ、`}`、または、行末のない最後のフィールド。 -/
def LinesStop (r : List Tok) : Prop :=
  r = [] ∨ r = [.comment] ∨ (∃ r', r = .rbrace :: r') ∨
    (∃ f e r0, FieldP f e ∧ (r0 = [] ∨ r0 = [.comment]) ∧ r = f ++ r0)

theorem fieldP_head : ∀ {f : List Tok} {e : Entry}, FieldP f e →
    ∃ t f', f = t :: f' ∧ (t = .plus ∨ t = .minus ∨ t = .star ∨ ∃ s, t = .ident s)
  | _, _, .typ m nm ts c x _ _ => by
    cases m with
    | none => exact ⟨.ident nm, _, rfl, .inr (.inr (.inr ⟨nm, rfl⟩))⟩
    | some m => cases m <;> simp [markToks]
  | _, _, .change nm t1 t2 c c' x x' _ _ => ⟨.star, _, rfl, .inr (.inr (.inl rfl))⟩
  | _, _, .block m nm ts es c x _ _ _ => by
    cases m with
    | none => exact ⟨.ident nm, _, rfl, .inr (.inr (.inr ⟨nm, rfl⟩))⟩
    | some m => cases m <;> simp [markToks]

theorem blockP_head : ∀ {pre : List Tok} {es : List Entry}, BlockP pre es → ∃ t, pre = .lbrace :: t
  | _, _, .empty => ⟨_, rfl⟩
  | _, _, .body _ _ _ _ _ => ⟨_, rfl⟩

theorem lineEnd_head {le : List Tok} (h : LineEnd le) : ∃ t le', le = t :: le' ∧ (t = .newline ∨ t = .comment) := by
  cases h
  · exact ⟨.newline, [], rfl, .inl rfl⟩
  · exact ⟨.comment, [.newline], rfl, .inr rfl⟩

theorem followF_of_lineEnd {le : List Tok} (h : LineEnd le) (r : List Tok) : FollowF (le ++ r) := by
  cases h
  · exact .inr (.inl ⟨r, rfl⟩)
  · exact .inr (.inr ⟨_, rfl⟩)

theorem markToks_len (m : Option Marker) : (markToks m).length ≤ 1 := by
  cases m with
  | none => simp [markToks]
  | some m => cases m <;> simp [markToks]

theorem ft_typ (j : Nat) (m : Option Marker) (ts r : List Tok) (c x : Ty) (hm : m ≠ some .changed)
    (hr : FollowF r) (h : typePair j (ts ++ r) = some ((c, x), r)) :
    fieldTypes (j + 1) m (.colon :: (ts ++ r)) = some ((c, x), r) := by
  have hm' : (m == some Marker.changed) = false := by simpa using hm
  rcases hr with rfl | ⟨r', rfl⟩ | ⟨r', rfl⟩ <;> (try simp only [List.append_nil] at h) <;> simp [fieldTypes, h, hm']

theorem ft_change (j : Nat) (t1 t2 r : List Tok) (c c' x x' : Ty)
    (h1 : typePair j (t1 ++ .arrow :: (t2 ++ r)) = some ((c, c'), .arrow :: (t2 ++ r)))
    (h2 : typePair j (t2 ++ r) = some ((x', x), r)) :
    fieldTypes (j + 1) (some .changed) (.colon :: (t1 ++ .arrow :: (t2 ++ r))) = some ((c, x), r) := by
  simp [fieldTypes, h1, h2]

theorem ft_block (j : Nat) (m : Option Marker) (ts r : List Tok) (c x : Props) (hm : m ≠ some .changed)
    (t : List Tok) (hts : ts = .lbrace :: t) (h : bracedBody j (ts ++ r) = some ((c, x), r)) :
    fieldTypes (j + 1) m (ts ++ r) = some ((.obj c, .obj x), r) := by
  subst hts
  have hm' : (m == some Marker.changed) = false := by simpa using hm
  simp only [List.cons_append] at h ⊢
  simp [fieldTypes, hm', h]

theorem field_of_ft (k : Nat) (m : Option Marker) (nm : String) (ts' r : List Tok) (c x : Ty)
    (h : fieldTypes k m ts' = some ((c, x), r)) :
    field (k + 1) (markToks m ++ .ident nm :: ts') = some ((m, nm, c, x), r) := by
  unfold field
  rw [markerOf_mark]
  simp [h]

theorem lines_stop_rbrace (r : List Tok) (n : Nat) (hs : ∃ r', r = .rbrace :: r') (hn : 3 * r.length + 4 ≤ n) :
    lines n r = some ([], r) := by
  obtain ⟨r', rfl⟩ := hs
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
  simp [lines, lineEnd]

mutual
  theorem typeP_complete : ∀ {pre : List Tok} {c x : Ty}, TypeP pre c x → ∀ (r : List Tok) (n : Nat),
      FollowT r → 3 * (pre ++ r).length + 3 ≤ n → typePair n (pre ++ r) = some ((c, x), r)
    | _, _, _, .scalar ts t hs, r, n, hr, hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have := scalar_complete ts r t hs hr
      cases hs with
      | mk nm s mt md hb hm =>
        simp only [List.cons_append] at this ⊢
        simp [typePair, this]
    | _, _, _, .ref nn, r, n, hr, hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [typePair]
    | _, _, _, .arrScalar ts t hs, r, n, hr, hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have := scalar_complete ts r t hs hr
      cases hs with
      | mk nm s mt md hb hm =>
        simp only [List.cons_append] at this ⊢
        simp [typePair, this]
    | _, _, _, .arrRef nn, r, n, hr, hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [typePair]
    | _, _, _, .arrBlock ts es c x hblk hf, r, n, hr, hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hb := blockP_complete hblk r m c x hf (by simp at hn ⊢; omega)
      obtain ⟨t, rfl⟩ := blockP_head hblk
      simp only [List.cons_append] at hb ⊢
      simp [typePair, hb]

  theorem blockP_complete : ∀ {pre : List Tok} {es : List Entry}, BlockP pre es → ∀ (r : List Tok) (n : Nat)
      (c x : Props), Fold es c x → 3 * (pre ++ r).length + 2 ≤ n → bracedBody n (pre ++ r) = some ((c, x), r)
    | _, _, .empty, r, n, c, x, hf, hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      cases hf
      simp [bracedBody]
    | _, _, .body le ts es hle hL, r, n, c, x, hf, hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      have hl := linesP_complete (fun r => ∃ r', r = .rbrace :: r') lines_stop_rbrace hL (.rbrace :: r) m ⟨r, rfl⟩
        (by cases hle <;> simp at hn ⊢ <;> omega)
      have hfe := foldEntries_complete es c x hf
      cases hle <;> simp [bracedBody, lineEnd] at hl ⊢ <;> simp [hl, hfe]

  theorem fieldP_complete : ∀ {f : List Tok} {e : Entry}, FieldP f e → ∀ (r : List Tok) (n : Nat),
      FollowF r → 3 * (f ++ r).length + 3 ≤ n → field n (f ++ r) = some (e, r)
    | _, _, .typ m nm ts c x hm hT, r, n, hr, hn => by
      have hml := markToks_len m
      simp only [List.length_append, List.length_cons] at hn
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
      have hT' := typeP_complete hT r j hr.toT (by
        simp only [List.length_append]; omega)
      have e : (markToks m ++ .ident nm :: .colon :: ts) ++ r = markToks m ++ .ident nm :: (.colon :: (ts ++ r)) := by simp
      rw [e]
      exact field_of_ft _ m nm _ r c x (ft_typ j m ts r c x hm hr hT')
    | _, _, .change nm t1 t2 c c' x x' hT1 hT2, r, n, hr, hn => by
      simp only [List.length_append, List.length_cons, markToks] at hn
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
      have h1 := typeP_complete hT1 (.arrow :: (t2 ++ r)) j (.inr (.inr (.inr ⟨_, rfl⟩))) (by
        simp only [List.length_append, List.length_cons]; omega)
      have h2 := typeP_complete hT2 r j hr.toT (by
        simp only [List.length_append]; omega)
      have e' : (.star :: .ident nm :: .colon :: t1 ++ .arrow :: t2) ++ r =
          markToks (some .changed) ++ .ident nm :: (.colon :: (t1 ++ .arrow :: (t2 ++ r))) := by simp [markToks]
      rw [e']
      exact field_of_ft _ _ nm _ r c x (ft_change j t1 t2 r c c' x x' (by simpa using h1) h2)
    | _, _, .block m nm ts es c x hm hB hf, r, n, hr, hn => by
      have hml := markToks_len m
      simp only [List.length_append, List.length_cons] at hn
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by
        obtain ⟨t0, h0⟩ := blockP_head hB
        subst h0
        simp only [List.length_cons] at hn
        omega⟩
      have hb := blockP_complete hB r j c x hf (by
        obtain ⟨t0, h0⟩ := blockP_head hB
        subst h0
        simp only [List.length_append, List.length_cons] at hn ⊢; omega)
      obtain ⟨t, rfl⟩ := blockP_head hB
      have e : (markToks m ++ .ident nm :: .lbrace :: t) ++ r = markToks m ++ .ident nm :: ((.lbrace :: t) ++ r) := by simp
      rw [e]
      exact field_of_ft _ m nm _ r _ _ (ft_block j m (.lbrace :: t) r c x hm t rfl hb)

  theorem linesP_complete (Stop : List Tok → Prop)
      (hStop : ∀ r n, Stop r → 3 * r.length + 4 ≤ n → lines n r = some ([], r)) :
      ∀ {pre : List Tok} {es : List Entry}, LinesP pre es → ∀ (r : List Tok) (n : Nat),
      Stop r → 3 * (pre ++ r).length + 4 ≤ n → lines n (pre ++ r) = some (es, r)
    | _, _, .nil, r, n, hs, hn => hStop r n hs (by simpa using hn)
    | _, _, .blank le rest es hle hL, r, n, hs, hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hlen : 1 ≤ le.length := by
        obtain ⟨t, le', rfl, _⟩ := lineEnd_head hle; simp
      have ih := linesP_complete Stop hStop hL r m hs (by
        simp only [List.length_append] at hn ⊢; omega)
      have e1 := lineEnd_complete _ (rest ++ r) hle
      cases hle <;> simp [lines, lineEnd] at ih e1 ⊢ <;> exact ih
    | _, _, .field f le rest e es hF hle hL, r, n, hs, hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hlen : 1 ≤ le.length := by
        obtain ⟨t, le', rfl, _⟩ := lineEnd_head hle; simp
      have hfld := fieldP_complete hF (le ++ (rest ++ r)) m (followF_of_lineEnd hle _) (by
        simp only [List.append_assoc, List.length_append] at hn ⊢; omega)
      have ihL := linesP_complete Stop hStop hL r m hs (by
        have := fieldP_head hF
        obtain ⟨t, f', hf', _⟩ := this
        subst hf'
        simp only [List.cons_append, List.length_append, List.length_cons] at hn ⊢; omega)
      have e1 := lineEnd_complete _ (rest ++ r) hle
      obtain ⟨t, f', hf', ht⟩ := fieldP_head hF
      subst hf'
      cases hle <;> simp only [List.cons_append, List.nil_append, List.append_assoc] at hfld e1 ihL ⊢ <;>
        rcases ht with rfl | rfl | rfl | ⟨s, rfl⟩ <;> simp [lines, lineEnd, hfld, e1, ihL]
end

theorem lines_stop (r : List Tok) (n : Nat) (hs : LinesStop r) (hn : 3 * r.length + 4 ≤ n) :
    lines n r = some ([], r) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases hs with rfl | rfl | ⟨r', rfl⟩ | ⟨f, e, r0, hF, hr0, rfl⟩
  · simp [lines, lineEnd]
  · simp [lines, lineEnd]
  · simp [lines, lineEnd]
  · obtain ⟨t, f', rfl, ht⟩ := fieldP_head hF
    have hfld := fieldP_complete hF r0 m (by rcases hr0 with rfl | rfl <;> simp [FollowF]) (by
      simp only [List.length_append, List.length_cons] at hn ⊢; omega)
    simp only [List.cons_append] at hfld
    rcases hr0 with rfl | rfl <;>
      rcases ht with rfl | rfl | rfl | ⟨s, rfl⟩ <;>
      (try simp only [List.append_nil] at hfld) <;>
      simp [lines, lineEnd, hfld]

/-- 行の並びの完全性：`LinesP` の導出があれば、`lines` は、それを読み切り、止まる位置で止まる。 -/
theorem lines_complete {pre : List Tok} {es : List Entry} (h : LinesP pre es) (r : List Tok) (n : Nat)
    (hs : LinesStop r) (hn : 3 * (pre ++ r).length + 4 ≤ n) : lines n (pre ++ r) = some (es, r) :=
  linesP_complete LinesStop lines_stop h r n hs hn

end Natsuzora.Contract
