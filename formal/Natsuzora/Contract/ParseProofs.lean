import Natsuzora.Contract.Parse
import Natsuzora.Spec.ContractParse

/-! 構文解析（`Contract/Parse.lean`）と文法（`Spec/ContractParse.lean`）の一致。最後の `parse_iff` が結論。

`_sound` は「解析器が成功すれば文法に合う」、逆向きは `_complete`。証明は、燃料についての帰納法と
相互帰納法で進む（各節の見出し参照）。定理の主張だけを追えば流れが分かり、証明の細部は監査用である。 -/

namespace Natsuzora.Contract

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ### 小さい解析器の健全性 -/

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
    · rw [ite_eq_left hd] at h; cases h
    · rw [ite_eq_right hd] at h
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


/-! ### 燃料についての帰納法（健全性） -/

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


/-! ### 小さい解析器の完全性と「直後に来てよいトークン」 -/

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
    rw [ite_eq_right hd, foldEntries_complete es c x hf]
    simp


/-! ### 完全性の準備：頭のトークンと止まる位置 -/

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

/-! ### 完全性（相互帰納） -/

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


/-! ### 名前の重複と型参照 -/

theorem nodupNames_iff : ∀ xs : List String, nodupNames xs = true ↔ xs.Nodup
  | [] => by simp [nodupNames]
  | x :: xs => by
    simp only [nodupNames, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, nodupNames_iff xs]
    simp [List.contains_eq_any_beq]

mutual
  theorem Ty.refsDefined_iff (defs : List String) : ∀ t : Ty, t.refsDefined defs = true ↔ ∀ k, RefIn t k → k ∈ defs
    | .ref n => by
      simp only [Ty.refsDefined, List.contains_eq_any_beq, List.any_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨a, ha, rfl⟩ k hk
        cases hk; exact ha
      · intro h; exact ⟨n, h n (.ref n), rfl⟩
    | .arr t => by
      simp only [Ty.refsDefined]
      rw [Ty.refsDefined_iff defs t]
      constructor
      · intro h k hk; cases hk with | arr _ _ h' => exact h k h'
      · intro h k hk; exact h k (.arr t k hk)
    | .obj ps => by
      simp only [Ty.refsDefined]
      rw [Props.refsDefined_iff defs ps]
      constructor
      · intro h k hk; cases hk with | obj _ _ h' => exact h k h'
      · intro h k hk; exact h k (.obj ps k hk)
    | .scalar s m => by
      simp only [Ty.refsDefined]
      constructor
      · intro _ k hk; cases hk
      · intro _; trivial

  theorem Props.refsDefined_iff (defs : List String) : ∀ ps : Props, ps.refsDefined defs = true ↔ ∀ k, RefInProps ps k → k ∈ defs
    | .nil => by
      simp only [Props.refsDefined]
      constructor
      · intro _ k hk; cases hk
      · intro _; trivial
    | .cons n t r => by
      simp only [Props.refsDefined, Bool.and_eq_true]
      rw [Ty.refsDefined_iff defs t, Props.refsDefined_iff defs r]
      constructor
      · rintro ⟨h1, h2⟩ k hk
        cases hk with
        | head _ _ _ _ h => exact h1 k h
        | tail _ _ _ _ h => exact h2 k h
      · intro h
        exact ⟨fun k hk => h k (.head n t r k hk), fun k hk => h k (.tail n t r k hk)⟩
end

theorem optAll_iff {α : Type} (o : Option α) (p : α → Bool) : o.all p = true ↔ ∀ x, o = some x → p x = true := by
  cases o <;> simp

theorem refsDefined_iff (d : Doc) : d.refsDefined = true ↔ Doc.RefsDefined d := by
  unfold Doc.refsDefined Doc.RefsDefined
  simp only [Bool.and_eq_true, List.all_eq_true, Prod.forall, optAll_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun n t k hnt hk => ?_, fun n f k hnf hk => ?_⟩
    · obtain ⟨hb, hx⟩ := h1 n t hnt
      rcases hk with hk | ⟨x, hx', hk⟩
      · exact (Props.refsDefined_iff _ _).mp hb k hk
      · exact (Props.refsDefined_iff _ _).mp (hx x hx') k hk
    · obtain ⟨hb, hx⟩ := h2 n f hnf
      rcases hk with hk | ⟨x, hx', hk⟩
      · exact (Ty.refsDefined_iff _ _).mp hb k hk
      · exact (Ty.refsDefined_iff _ _).mp (hx x hx') k hk
  · rintro ⟨h1, h2⟩
    refine ⟨fun n t hnt => ⟨?_, fun x hx => ?_⟩, fun n f hnf => ⟨?_, fun x hx => ?_⟩⟩
    · exact (Props.refsDefined_iff _ _).mpr fun k hk => h1 n t k hnt (.inl hk)
    · exact (Props.refsDefined_iff _ _).mpr fun k hk => h1 n t k hnt (.inr ⟨x, hx, hk⟩)
    · exact (Ty.refsDefined_iff _ _).mpr fun k hk => h2 n f k hnf (.inl hk)
    · exact (Ty.refsDefined_iff _ _).mpr fun k hk => h2 n f k hnf (.inr ⟨x, hx, hk⟩)


/-! ### 文書全体の健全性 -/

theorem typeDoc_cond (m : Option Marker) (x c : Props) :
    (⟨m, if (m == some Marker.added) = true then x else c,
      if (m == none && x != c) = true then some x else none⟩ : TypeDoc) =
    ⟨m, if m = some .added then x else c, if m = none ∧ x ≠ c then some x else none⟩ := by
  simp only [beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]

theorem typeDef_sound (n : Nat) (ts : List Tok) (t : String × TypeDoc) (r : List Tok)
    (h : typeDef n ts = some (t, r)) : ∃ d, ts = d ++ r ∧ TypeDefP d t := by
  unfold typeDef at h
  generalize hmk : markerOf ts = mk at h
  obtain ⟨m, ts1⟩ := mk
  simp only at h
  split at h
  · rename_i name ts2
    by_cases hm : m = some .changed
    · subst hm; simp at h
    · have hm' : (m == some Marker.changed) = false := by simpa using hm
      rw [hm'] at h
      simp only [Bool.false_eq_true, if_false] at h
      split at h
      · rename_i t3
        split at h
        · rename_i c x r0 hbb
          cases h
          obtain ⟨pre, es, e1, hblk, hf⟩ := (sound_all n).2.2.1 _ _ _ _ hbb
          have e0 := markerOf_sound _ _ _ hmk
          refine ⟨markToks m ++ .ident "type" :: .typeName name :: pre, ?_, ?_⟩
          · rw [e0]
            simp [e1]
          · have := TypeDefP.mk m name pre es c x hm hblk hf
            rw [← typeDoc_cond] at this
            exact this
        · cases h
      · cases h
  · cases h


theorem typesLoop_sound : ∀ (n : Nat) (ts : List Tok) (types : List (String × TypeDoc)) (rest : List Tok),
    typesLoop n ts = some (types, rest) → ∃ t1, ts = t1 ++ rest ∧ TypesP t1 types := by
  intro n
  induction n with
  | zero => intro ts types rest h; simp [typesLoop] at h
  | succ n ih =>
    intro ts types rest h
    unfold typesLoop at h
    split at h
    · rename_i r0 hle
      obtain ⟨le, e1, hle'⟩ := lineEnd_sound _ _ hle
      obtain ⟨t1, e2, hT⟩ := ih _ _ _ h
      exact ⟨le ++ t1, by rw [e1, e2]; simp, .blank le t1 types hle' hT⟩
    · rename_i hle
      by_cases hd : typeDefStart ts = true
      · rw [ite_eq_left hd] at h
        split at h
        · cases h
        · rename_i t r0 hdef
          obtain ⟨d, e0, hD⟩ := typeDef_sound _ _ _ _ hdef
          split at h
          · rename_i r' hle2
            split at h
            · rename_i ts' r'' hli
              cases h
              obtain ⟨le, e3, hle'⟩ := lineEnd_sound _ _ hle2
              obtain ⟨t1, e2, hT⟩ := ih _ _ _ hli
              exact ⟨d ++ le ++ t1, by rw [e0, e3, e2]; simp, .def d le t1 t ts' hD hle' hT⟩
            · cases h
          · cases h
            exact ⟨[], rfl, .nil⟩
      · rw [ite_eq_right hd] at h
        cases h
        exact ⟨[], rfl, .nil⟩

theorem rootLines_sound (n : Nat) (ts : List Tok) (es : List Entry) (h : rootLines n ts = some es) :
    RootP ts es := by
  unfold rootLines at h
  split at h
  · cases h
  · rename_i es0 rest hli
    obtain ⟨pre, e1, hL⟩ := (sound_all n).2.2.2.2 _ _ _ hli
    by_cases hr : (rest == [] || rest == [Tok.comment]) = true
    · rw [ite_eq_left hr] at h
      cases h
      simp only [Bool.or_eq_true, beq_iff_eq] at hr
      rcases hr with rfl | rfl
      · rw [e1]; simpa using RootP.lines pre es hL
      · rw [e1]; exact RootP.onlyComment pre es hL
    · rw [ite_eq_right hr] at h
      split at h
      · rename_i e r hfld
        obtain ⟨f, e2, hF⟩ := (sound_all n).2.2.2.1 _ _ _ hfld
        by_cases hr2 : (r == [] || r == [Tok.comment]) = true
        · rw [ite_eq_left hr2] at h
          cases h
          simp only [Bool.or_eq_true, beq_iff_eq] at hr2
          rcases hr2 with rfl | rfl
          · rw [e1, e2]; simpa using RootP.last pre f es0 e hL hF
          · rw [e1, e2]; simpa using RootP.lastComment pre f es0 e hL hF
        · rw [ite_eq_right hr2] at h; cases h
      · cases h


/-- `fin` の結果：重複がなく、型参照が定義済みなら、文書。 -/
theorem fin_cases (types : List (String × TypeDoc)) (es : List Entry) (d : Doc)
    (h : (if nodupNames (types.map (·.1)) && nodupNames (es.map (·.2.1)) then
      (if (({ types := types, fields := es.map Entry.toField } : Doc).refsDefined) = true then
        some ({ types := types, fields := es.map Entry.toField } : Doc) else none) else none) = some d) :
    (types.map (·.1)).Nodup ∧ (es.map (·.2.1)).Nodup ∧ Doc.RefsDefined ⟨types, es.map Entry.toField⟩ ∧
      d = ⟨types, es.map Entry.toField⟩ := by
  by_cases h1 : (nodupNames (types.map (·.1)) && nodupNames (es.map (·.2.1))) = true
  · rw [ite_eq_left h1] at h
    by_cases h2 : (({ types := types, fields := es.map Entry.toField } : Doc).refsDefined) = true
    · rw [ite_eq_left h2] at h
      cases h
      simp only [Bool.and_eq_true, nodupNames_iff] at h1
      exact ⟨h1.1, h1.2, (refsDefined_iff _).mp h2, rfl⟩
    · rw [ite_eq_right h2] at h; cases h
  · rw [ite_eq_right h1] at h; cases h

theorem parseTokens_sound (ts : List Tok) (d : Doc) (h : parseTokens ts = some d) : DocP ts d := by
  unfold parseTokens at h
  simp only [] at h
  split at h
  · cases h
  · rename_i types rest hty
    obtain ⟨t1, e1, hT⟩ := typesLoop_sound _ _ _ _ hty
    split at h
    · rename_i hds
      split at h
      · rename_i t r hdef
        obtain ⟨dd, e2, hD⟩ := typeDef_sound _ _ _ _ hdef
        by_cases hr : (r == [] || r == [Tok.comment]) = true
        · rw [ite_eq_left hr] at h
          obtain ⟨hn1, _, hr1, rfl⟩ := fin_cases (types ++ [t]) [] d (by simpa using h)
          simp only [List.map_nil] at hr1 ⊢
          simp only [Bool.or_eq_true, beq_iff_eq] at hr
          rcases hr with rfl | rfl
          · rw [e1, e2]; simpa using DocP.endsWithType t1 dd types t hT hD hn1 hr1
          · rw [e1, e2]; simpa using DocP.endsWithTypeComment t1 dd types t hT hD hn1 hr1
        · rw [ite_eq_right hr] at h; cases h
      · cases h
    · split at h
      · rename_i es hroot
        obtain ⟨hn1, hn2, hr1, rfl⟩ := fin_cases types es d (by simpa using h)
        rw [e1]
        exact DocP.mk t1 rest types es hT (rootLines_sound _ _ _ hroot) hn1 hn2 hr1
      · cases h


/-! ### 文書全体の完全性の準備 -/

theorem typeDefP_head : ∀ {d : List Tok} {t : String × TypeDoc}, TypeDefP d t →
    ∃ tk d', d = tk :: d' ∧ (tk = .plus ∨ tk = .minus ∨ tk = .star ∨ tk = .ident "type")
  | _, _, .mk m nm bs es c x _ _ _ => by
    cases m with
    | none => exact ⟨.ident "type", _, rfl, .inr (.inr (.inr rfl))⟩
    | some m => cases m <;> simp [markToks]

theorem typeDefStart_mark (m : Option Marker) (nm : String) (bs : List Tok) :
    typeDefStart (markToks m ++ .ident "type" :: .typeName nm :: bs) = true := by
  unfold typeDefStart
  rw [markerOf_mark]
  rfl

theorem typeDefStart_of {d : List Tok} {t : String × TypeDoc} (hD : TypeDefP d t) (x : List Tok) :
    typeDefStart (d ++ x) = true := by
  cases hD with
  | mk m' nm bs es c x' hm hB hf => simpa using typeDefStart_mark m' nm (bs ++ x)

theorem lineEnd_none_of_head {tk : Tok} {ts : List Tok} (h : tk ≠ .newline ∧ tk ≠ .comment) :
    lineEnd (tk :: ts) = none := by
  cases tk <;> simp [lineEnd] at h ⊢

theorem lineEnd_none_field {f : List Tok} {e : Entry} (hF : FieldP f e) (x : List Tok) :
    lineEnd (f ++ x) = none := by
  obtain ⟨t, f', rfl, ht⟩ := fieldP_head hF
  apply lineEnd_none_of_head
  rcases ht with rfl | rfl | rfl | ⟨s, rfl⟩ <;> simp

theorem lineEnd_none_typeDef {d : List Tok} {t : String × TypeDoc} (hD : TypeDefP d t) (x : List Tok) :
    lineEnd (d ++ x) = none := by
  obtain ⟨tk, d', rfl, ht⟩ := typeDefP_head hD
  apply lineEnd_none_of_head
  rcases ht with rfl | rfl | rfl | rfl <;> simp

theorem typeDefStart_false_field {f : List Tok} {e : Entry} (hF : FieldP f e) (x : List Tok) :
    typeDefStart (f ++ x) = false := by
  cases hF with
  | typ m nm ts c x' hm hT =>
    unfold typeDefStart
    simp only [List.append_assoc, List.cons_append]
    rw [markerOf_mark]
    simp
  | change nm t1 t2 c c' x' x'' hT1 hT2 =>
    simp [typeDefStart, markerOf]
  | block m nm ts es c x' hm hB hf =>
    obtain ⟨t, rfl⟩ := blockP_head hB
    unfold typeDefStart
    simp only [List.append_assoc, List.cons_append]
    rw [markerOf_mark]
    simp

theorem typeDef_complete (n : Nat) (d r : List Tok) (t : String × TypeDoc) (hD : TypeDefP d t)
    (hn : 3 * (d ++ r).length + 2 ≤ n) : typeDef n (d ++ r) = some (t, r) := by
  cases hD with
  | mk m nm bs es c x hm hB hf =>
    obtain ⟨t0, rfl⟩ := blockP_head hB
    have hml := markToks_len m
    have hb := blockP_complete hB r n c x hf (by
      simp only [List.length_append, List.length_cons] at hn ⊢; omega)
    have hm' : (m == some Marker.changed) = false := by simpa using hm
    have e : (markToks m ++ .ident "type" :: .typeName nm :: .lbrace :: t0) ++ r =
        markToks m ++ .ident "type" :: .typeName nm :: .lbrace :: (t0 ++ r) := by simp
    rw [e]
    unfold typeDef
    rw [markerOf_mark]
    simp only [hm', Bool.false_eq_true, if_false]
    simp only [List.cons_append] at hb
    simp only [hb]
    rw [typeDoc_cond]

/-- 型定義の節が止まる位置：行末でなく、型定義の始まりでないか、行末のない最後の型定義。 -/
def TypesStop (r : List Tok) : Prop :=
  lineEnd r = none ∧ (typeDefStart r = false ∨
    ∃ d t r0, TypeDefP d t ∧ (r0 = [] ∨ r0 = [.comment]) ∧ r = d ++ r0)

theorem typesLoop_complete {t1 : List Tok} {types : List (String × TypeDoc)} (h : TypesP t1 types) :
    ∀ (r : List Tok) (n : Nat), TypesStop r → 3 * (t1 ++ r).length + 4 ≤ n →
      typesLoop n (t1 ++ r) = some (types, r) := by
  induction h with
  | nil =>
    intro r n hs hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨hl, hs2⟩ := hs
    rcases hs2 with hf | ⟨d, t, r0, hD, hr0, rfl⟩
    · simp [typesLoop, hl, hf]
    · have hdef := typeDef_complete m d r0 t hD (by simp at hn ⊢; omega)
      have hst := typeDefStart_of hD r0
      have l0 : lineEnd ([] : List Tok) = none := rfl
      have l1 : lineEnd [Tok.comment] = none := rfl
      rcases hr0 with rfl | rfl
      · simp only [List.nil_append, typesLoop, hl, hst, hdef, l0, if_true]
      · simp only [List.nil_append, typesLoop, hl, hst, hdef, l1, if_true]
  | blank le rest ts hle hT ih =>
    intro r n hs hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hlen : 1 ≤ le.length := by obtain ⟨t, le', rfl, _⟩ := lineEnd_head hle; simp
    have ih' := ih r m hs (by simp only [List.length_append] at hn ⊢; omega)
    have e1 := lineEnd_complete le (rest ++ r) hle
    simp only [List.append_assoc]
    unfold typesLoop
    rw [e1]
    exact ih'
  | «def» d le rest t ts hD hle hT ih =>
    intro r n hs hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hlen : 1 ≤ le.length := by obtain ⟨t, le', rfl, _⟩ := lineEnd_head hle; simp
    have hdl : 2 ≤ d.length := by
      cases hD with
      | mk m' nm bs es c x hm hB hf =>
        have := markToks_len m'
        simp only [List.length_append, List.length_cons]
        omega
    have ih' := ih r m hs (by simp only [List.length_append] at hn ⊢; omega)
    have hdef := typeDef_complete m d (le ++ rest ++ r) t hD (by simp only [List.length_append] at hn ⊢; omega)
    have hst := typeDefStart_of hD (le ++ rest ++ r)
    have e1 := lineEnd_complete le (rest ++ r) hle
    have hne := lineEnd_none_typeDef hD (le ++ rest ++ r)
    simp only [List.append_assoc] at hdef hst hne ⊢
    unfold typesLoop
    rw [hne]
    simp only [hst, if_true, hdef, e1, ih']


/-! ### 完全性：行の分割から文書全体へ -/

theorem lines_split : ∀ {pre : List Tok} {es : List Entry}, LinesP pre es →
    ∃ b pre', LinesP b [] ∧ pre = b ++ pre' ∧ LinesP pre' es ∧ (pre' = [] ∨ ∃ f e x, FieldP f e ∧ pre' = f ++ x)
  | _, _, .nil => ⟨[], [], .nil, rfl, .nil, .inl rfl⟩
  | _, _, .blank le rest es hle hL => by
    obtain ⟨b, p', hb, e, hL', hh⟩ := lines_split hL
    exact ⟨le ++ b, p', .blank le b [] hle hb, by rw [e]; simp, hL', hh⟩
  | _, _, .field f le rest e es hF hle hL =>
    ⟨[], f ++ le ++ rest, .nil, rfl, .field f le rest e es hF hle hL, .inr ⟨f, e, le ++ rest, hF, by simp⟩⟩

theorem linesNil_types : ∀ {b : List Tok} {es : List Entry}, LinesP b es → es = [] → TypesP b []
  | _, _, .nil, _ => .nil
  | _, _, .blank le rest es hle hL, h => .blank le rest [] hle (linesNil_types hL h)
  | _, _, .field .., h => by cases h

theorem typesP_append {t1 : List Tok} {types : List (String × TypeDoc)} (h : TypesP t1 types) :
    ∀ b, TypesP b [] → TypesP (t1 ++ b) types := by
  induction h with
  | nil => intro b hb; simpa using hb
  | blank le rest ts hle hT ih =>
    intro b hb
    simpa using TypesP.blank le (rest ++ b) ts hle (ih b hb)
  | «def» d le rest t ts hD hle hT ih =>
    intro b hb
    simpa using TypesP.def d le (rest ++ b) t ts hD hle (ih b hb)

/-- ルートの節の先頭：空、コメントだけ、またはフィールドの始まり。 -/
def RootHead (t : List Tok) : Prop :=
  t = [] ∨ t = [.comment] ∨ ∃ f e x, FieldP f e ∧ t = f ++ x

theorem rootP_split {t2 : List Tok} {es : List Entry} (h : RootP t2 es) :
    ∃ b t2', LinesP b [] ∧ t2 = b ++ t2' ∧ RootP t2' es ∧ RootHead t2' := by
  cases h with
  | lines ts es hL =>
    obtain ⟨b, p', hb, e, hL', hh⟩ := lines_split hL
    refine ⟨b, p', hb, e, .lines p' es hL', ?_⟩
    rcases hh with rfl | ⟨f, e', x, hF, rfl⟩
    · exact .inl rfl
    · exact .inr (.inr ⟨f, e', x, hF, rfl⟩)
  | last a f es e hL hF =>
    obtain ⟨b, a', hb, ea, hL', hh⟩ := lines_split hL
    refine ⟨b, a' ++ f, hb, by rw [ea]; simp, .last a' f es e hL' hF, ?_⟩
    rcases hh with rfl | ⟨f0, e0, x, hF0, rfl⟩
    · exact .inr (.inr ⟨f, e, [], hF, by simp⟩)
    · exact .inr (.inr ⟨f0, e0, x ++ f, hF0, by simp⟩)
  | lastComment a f es e hL hF =>
    obtain ⟨b, a', hb, ea, hL', hh⟩ := lines_split hL
    refine ⟨b, a' ++ f ++ [.comment], hb, by rw [ea]; simp, .lastComment a' f es e hL' hF, ?_⟩
    rcases hh with rfl | ⟨f0, e0, x, hF0, rfl⟩
    · exact .inr (.inr ⟨f, e, [.comment], hF, by simp⟩)
    · exact .inr (.inr ⟨f0, e0, x ++ f ++ [.comment], hF0, by simp⟩)
  | onlyComment a es hL =>
    obtain ⟨b, a', hb, ea, hL', hh⟩ := lines_split hL
    refine ⟨b, a' ++ [.comment], hb, by rw [ea]; simp, .onlyComment a' es hL', ?_⟩
    rcases hh with rfl | ⟨f0, e0, x, hF0, rfl⟩
    · exact .inr (.inl (by simp))
    · exact .inr (.inr ⟨f0, e0, x ++ [.comment], hF0, by simp⟩)

theorem typesStop_of_rootHead {t : List Tok} (h : RootHead t) : TypesStop t := by
  rcases h with rfl | rfl | ⟨f, e, x, hF, rfl⟩
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨lineEnd_none_field hF x, .inl (typeDefStart_false_field hF x)⟩

theorem field_not_stop {f : List Tok} {e : Entry} (_hF : FieldP f e) (r0 : List Tok) :
    (f ++ r0 == [] || f ++ r0 == [Tok.comment]) = false → True := fun _ => trivial

theorem field_ne (f : List Tok) (e : Entry) (hF : FieldP f e) (r0 : List Tok) (hr0 : r0 = [] ∨ r0 = [.comment]) :
    (f ++ r0 == [] || f ++ r0 == [Tok.comment]) = false := by
  obtain ⟨t, f', rfl, ht⟩ := fieldP_head hF
  rcases hr0 with rfl | rfl <;> rcases ht with rfl | rfl | rfl | ⟨s, rfl⟩ <;> simp

theorem rootLines_complete {t : List Tok} {es : List Entry} (h : RootP t es) (n : Nat)
    (hn : 3 * t.length + 4 ≤ n) : rootLines n t = some es := by
  unfold rootLines
  cases h with
  | lines ts es hL =>
    have := lines_complete hL [] n (.inl rfl) (by simpa using hn)
    simp only [List.append_nil] at this
    simp [this]
  | last a f es e hL hF =>
    have hl := lines_complete hL (f ++ []) n (.inr (.inr (.inr ⟨f, e, [], hF, .inl rfl, rfl⟩))) (by
      simp only [List.append_nil, List.length_append] at hn ⊢; omega)
    have hfld := fieldP_complete hF [] n (.inl rfl) (by
      simp only [List.append_nil, List.length_append] at hn ⊢; omega)
    simp only [List.append_nil] at hl hfld
    obtain ⟨t, f', rfl, ht⟩ := fieldP_head hF
    rcases ht with rfl | rfl | rfl | ⟨s, rfl⟩ <;> simp [hl, hfld]
  | lastComment a f es e hL hF =>
    have hl := lines_complete hL (f ++ [.comment]) n (.inr (.inr (.inr ⟨f, e, [.comment], hF, .inr rfl, rfl⟩))) (by
      simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil] at hn ⊢; omega)
    have hfld := fieldP_complete hF [.comment] n (.inr (.inr ⟨[], rfl⟩)) (by
      simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil] at hn ⊢; omega)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hl hfld ⊢
    obtain ⟨t, f', rfl, ht⟩ := fieldP_head hF
    simp only [List.cons_append] at hl hfld
    rcases ht with rfl | rfl | rfl | ⟨s, rfl⟩ <;> simp [hl, hfld]
  | onlyComment a es hL =>
    have := lines_complete hL [.comment] n (.inr (.inl rfl)) (by
      simp only [List.length_append, List.length_cons, List.length_nil] at hn ⊢; omega)
    simp [this]


theorem fin_complete (types : List (String × TypeDoc)) (es : List Entry)
    (hn1 : (types.map (·.1)).Nodup) (hn2 : (es.map (·.2.1)).Nodup) (hr : Doc.RefsDefined ⟨types, es.map Entry.toField⟩) :
    (if nodupNames (types.map (·.1)) && nodupNames (es.map (·.2.1)) then
      (if (({ types := types, fields := es.map Entry.toField } : Doc).refsDefined) = true then
        some ({ types := types, fields := es.map Entry.toField } : Doc) else none) else none) =
      some ⟨types, es.map Entry.toField⟩ := by
  have h1 : (nodupNames (types.map (·.1)) && nodupNames (es.map (·.2.1))) = true := by
    simp [nodupNames_iff, hn1, hn2]
  rw [ite_eq_left h1, ite_eq_left ((refsDefined_iff _).mpr hr)]

theorem parseTokens_complete {ts : List Tok} {d : Doc} (h : DocP ts d) : parseTokens ts = some d := by
  cases h with
  | mk t1 t2 types es hT hR hn1 hn2 hr =>
    obtain ⟨b, t2', hb, e2, hR', hh⟩ := rootP_split hR
    have hT' := typesP_append hT b (linesNil_types hb rfl)
    have hts := typesStop_of_rootHead hh
    have hst : typeDefStart t2' = false := by
      rcases hh with rfl | rfl | ⟨f, e, x, hF, rfl⟩
      · rfl
      · rfl
      · exact typeDefStart_false_field hF x
    have e3 : t1 ++ t2 = (t1 ++ b) ++ t2' := by rw [e2]; simp
    rw [e3]
    have hty := typesLoop_complete hT' t2' (3 * ((t1 ++ b) ++ t2').length + 8) hts (by omega)
    have hroot := rootLines_complete hR' (3 * ((t1 ++ b) ++ t2').length + 8) (by
      simp only [List.length_append]; omega)
    unfold parseTokens
    simp only [] 
    rw [hty]
    simp only [hst, Bool.false_eq_true, if_false, hroot]
    exact fin_complete types es hn1 hn2 hr
  | endsWithType t1 dd types t hT hD hn hr =>
    have hts : TypesStop dd := ⟨by simpa using lineEnd_none_typeDef hD [], .inr ⟨dd, t, [], hD, .inl rfl, by simp⟩⟩
    have hty := typesLoop_complete hT dd (3 * (t1 ++ dd).length + 8) hts (by omega)
    have hdef := typeDef_complete (3 * (t1 ++ dd).length + 8) dd [] t hD (by simp only [List.append_nil, List.length_append] at *; omega)
    simp only [List.append_nil] at hdef
    have hst := typeDefStart_of hD []
    simp only [List.append_nil] at hst
    unfold parseTokens
    simp only []
    rw [hty]
    simp only [hst, if_true, hdef]
    simpa using fin_complete (types ++ [t]) [] hn (by simp) (by simpa using hr)
  | endsWithTypeComment t1 dd types t hT hD hn hr =>
    have hts : TypesStop (dd ++ [.comment]) :=
      ⟨lineEnd_none_typeDef hD _, .inr ⟨dd, t, [.comment], hD, .inr rfl, rfl⟩⟩
    have e3 : t1 ++ dd ++ [Tok.comment] = t1 ++ (dd ++ [Tok.comment]) := by simp
    rw [e3]
    have hty := typesLoop_complete hT (dd ++ [.comment]) (3 * (t1 ++ (dd ++ [Tok.comment])).length + 8) hts (by
      omega)
    have hdef := typeDef_complete (3 * (t1 ++ (dd ++ [Tok.comment])).length + 8) dd [Tok.comment] t hD (by
      simp only [List.length_append, List.length_cons, List.length_nil] at *; omega)
    have hst := typeDefStart_of hD [Tok.comment]
    unfold parseTokens
    simp only []
    rw [hty]
    simp only [hst, if_true, hdef]
    simpa using fin_complete (types ++ [t]) [] hn (by simp) (by simpa using hr)

/-- パース（トークンの列から文書へ）は、文法（`Spec/ContractParse.lean`）と一致する。 -/
theorem parse_iff (ts : List Tok) (d : Doc) : parseTokens ts = some d ↔ DocP ts d :=
  ⟨parseTokens_sound ts d, parseTokens_complete⟩

end Natsuzora.Contract
