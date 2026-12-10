import Natsuzora.Proofs

/-! `applyTrim` の全体の性質（`spec/formal.md` の段階 6）と、`spec.md` §4.3 の例。 -/

namespace Natsuzora

/-! ### `spec.md` §4.3 の例

左 trim、右 trim、コメントやタグをまたぐ適用範囲を、`applyTrim` 全体で固定する。 -/

/-- §4.3.1 の例：`line1\n  {[-` は `line1\n` になる。 -/
example : applyTrim [Tok.text "line1\n  ", Tok.tag true false ['x']] =
    [Item.text "line1\n", Item.tag ['x']] := rfl

/-- 最後の行に空白以外があれば、左 trim は何も削らない。 -/
example : applyTrim [Tok.text "a  ", Tok.tag true false ['x']] =
    [Item.text "a  ", Item.tag ['x']] := rfl

/-- §4.3.2 の例：`-]}  \nafter` は `after` になる。 -/
example : applyTrim [Tok.tag false true ['x'], Tok.text "  \nafter"] =
    [Item.tag ['x'], Item.text "after"] := rfl

/-- 右 trim は、改行がなければ何も削らない。 -/
example : applyTrim [Tok.tag false true ['x'], Tok.text "  b"] =
    [Item.tag ['x'], Item.text "  b"] := rfl

/-- 左 trim は、間のコメントをまたいで、手前のテキストに効く（§4.3.3）。 -/
example : applyTrim [Tok.text "a\n ", Tok.tag false false ['%', ' ', 'c'], Tok.tag true false ['x']] =
    [Item.text "a\n", Item.tag ['x']] := rfl

/-- 右 trim の指定は、間のコメントをまたいで、次のテキストに効く（§4.3.3）。 -/
example : applyTrim [Tok.tag false true ['x'], Tok.tag false false ['%', ' ', 'c'], Tok.text "  \nb"] =
    [Item.tag ['x'], Item.text "b"] := rfl

/-- 左 trim でテキストが空になっても、そのテキストは出力に残る（§4.3.3）。 -/
example : applyTrim [Tok.text "  ", Tok.tag true false ['x']] =
    [Item.text "", Item.tag ['x']] := rfl

/-- 右 trim でテキストが空になると、そのテキストは出力から消える。 -/
example : applyTrim [Tok.tag false true ['x'], Tok.text "  \n", Tok.tag false false ['y']] =
    [Item.tag ['x'], Item.tag ['y']] := rfl

/-- `\r\n` は 1 組として削る。 -/
example : applyTrim [Tok.tag false true ['x'], Tok.text "\r\nb"] =
    [Item.tag ['x'], Item.text "b"] := rfl

/-- 両側の trim：行が空白だけの行にあるタグは、その行を消す。 -/
example : applyTrim [Tok.text "a\n  ", Tok.tag true true ['x'], Tok.text "  \nb"] =
    [Item.text "a\n", Item.tag ['x'], Item.text "b"] := rfl

/-! ### タグは変わらない：trim が変えるのはテキストだけ -/

def tagsOf (is : List Item) : List (List Char) :=
  is.filterMap fun | .tag i => some i | .text _ => none

/-- コメント（内側が `%` で始まるタグ）を除いた、タグの内側の列。 -/
def tokTags (toks : List Tok) : List (List Char) :=
  toks.filterMap fun
    | .tag _ _ i => if i.head? == some '%' then none else some i
    | .text _ => none

theorem tagsOf_modifyLastText (f : String → String) :
    ∀ is : List Item, tagsOf (modifyLastText f is) = tagsOf is
  | [] => rfl
  | .text s :: rest => by simp [modifyLastText, tagsOf]
  | .tag i :: rest => by
    simp [modifyLastText, tagsOf] at *
    exact tagsOf_modifyLastText f rest

theorem tagsOf_reverse (is : List Item) : tagsOf is.reverse = (tagsOf is).reverse := by
  simp [tagsOf, List.filterMap_reverse]

theorem tagsOf_ite (c : Prop) [Decidable c] (o : List Item) (x : String) :
    tagsOf (if c then o else Item.text x :: o) = tagsOf o := by
  split <;> simp [tagsOf]

theorem tagsOf_step_text (st : TrimState) (s : String) :
    tagsOf (st.step (.text s)).out = tagsOf st.out := by
  simp only [TrimState.step]
  exact tagsOf_ite _ _ _

theorem tagsOf_step_tag (st : TrimState) (l r : Bool) (i : List Char) :
    tagsOf (st.step (.tag l r i)).out =
      (if i.head? = some '%' then [] else [i]) ++ tagsOf st.out := by
  have hm : tagsOf (if l = true then modifyLastText trimTrailing st.out else st.out) =
      tagsOf st.out := by
    by_cases hl : l = true
    · simp only [hl, ite_true]; exact tagsOf_modifyLastText _ _
    · simp [hl]
  simp only [TrimState.step]
  by_cases hc : i.head? = some '%'
  · simp [hc, hm]
  · have : tagsOf (Item.tag i :: (if l = true then modifyLastText trimTrailing st.out else st.out))
        = i :: tagsOf (if l = true then modifyLastText trimTrailing st.out else st.out) := rfl
    simp [hc, this, hm]

theorem tagsOf_fold : ∀ (toks : List Tok) (st : TrimState),
    tagsOf (toks.foldl TrimState.step st).out = (tokTags toks).reverse ++ tagsOf st.out
  | [], st => by simp [tokTags]
  | .text s :: rest, st => by
    rw [List.foldl_cons, tagsOf_fold rest, tagsOf_step_text]
    simp [tokTags]
  | .tag l r i :: rest, st => by
    rw [List.foldl_cons, tagsOf_fold rest, tagsOf_step_tag]
    by_cases hc : i.head? = some '%'
    · simp [hc, tokTags]
    · simp [hc, tokTags]

/-- `applyTrim` は、タグ（コメントを除く）を、そのままの順序で残す。変えるのはテキストだけである。 -/
theorem applyTrim_tags (toks : List Tok) : tagsOf (applyTrim toks) = tokTags toks := by
  unfold applyTrim
  rw [tagsOf_reverse, tagsOf_fold]
  simp [tagsOf]

/-! ### テキストから削られるのは空白だけ -/

/-- `t` は、`s` の前後から空白だけを削ったもの。 -/
def WsInfix (s t : List Char) : Prop :=
  ∃ pre post, s = pre ++ t ++ post ∧ (∀ c ∈ pre, isWs c = true) ∧ ∀ c ∈ post, isWs c = true

theorem WsInfix.refl (s : List Char) : WsInfix s s := ⟨[], [], by simp, by simp, by simp⟩

theorem WsInfix.trans {a b c : List Char} (h1 : WsInfix a b) (h2 : WsInfix b c) : WsInfix a c := by
  obtain ⟨p1, q1, rfl, hp1, hq1⟩ := h1
  obtain ⟨p2, q2, rfl, hp2, hq2⟩ := h2
  refine ⟨p1 ++ p2, q2 ++ q1, by simp, ?_, ?_⟩
  · intro x hx; simp at hx; rcases hx with hx | hx; exact hp1 x hx; exact hp2 x hx
  · intro x hx; simp at hx; rcases hx with hx | hx; exact hq2 x hx; exact hq1 x hx

theorem isHSpace_isWs (c : Char) (h : isHSpace c = true) : isWs c = true := by
  simp only [isHSpace, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> decide

theorem wsInfix_trimLeadingL (l : List Char) : WsInfix l (trimLeadingL l) := by
  obtain ⟨hs, nl, hh, hnl, hl⟩ := trimLeading_removes_only_hspace_and_a_break l
  refine ⟨hs ++ nl, [], by simpa using hl, ?_, by simp⟩
  intro c hc
  simp only [List.mem_append] at hc
  rcases hc with hc | hc
  · exact isHSpace_isWs c (hh c hc)
  · rcases hnl with rfl | rfl | rfl | rfl <;> simp at hc <;> (rcases hc with rfl | rfl <;> decide)

theorem wsInfix_trimTrailingL (l : List Char) : WsInfix l (trimTrailingL l) := by
  obtain ⟨tl, h, htl⟩ := trimTrailing_removes_only_hspace l
  exact ⟨[], tl, by simpa using h, by simp, fun c hc => isHSpace_isWs c (htl c hc)⟩

theorem wsInfix_trimLeading (s : String) : WsInfix s.toList (trimLeading s).toList := by
  simpa [trimLeading] using wsInfix_trimLeadingL s.toList

theorem wsInfix_trimTrailing (s : String) : WsInfix s.toList (trimTrailing s).toList := by
  simpa [trimTrailing] using wsInfix_trimTrailingL s.toList

def textsOf (is : List Item) : List String :=
  is.filterMap fun | .text s => some s | .tag _ => none

def tokTexts (toks : List Tok) : List String :=
  toks.filterMap fun | .text s => some s | .tag .. => none

/-- すべてのテキストが、`seen` のどれかから、空白だけを削ったもの。 -/
def Good (seen : List String) (o : List Item) : Prop :=
  ∀ s' ∈ textsOf o, ∃ s ∈ seen, WsInfix s.toList s'.toList

theorem Good.modifyLast (seen : List String) : ∀ (o : List Item), Good seen o →
    Good seen (modifyLastText trimTrailing o)
  | [], h => h
  | .text s :: rest, h => by
    intro s' hs'
    simp [modifyLastText, textsOf] at hs'
    rcases hs' with rfl | hs'
    · obtain ⟨t, ht, hw⟩ := h s (by simp [textsOf])
      exact ⟨t, ht, hw.trans (wsInfix_trimTrailing s)⟩
    · exact h s' (by simp [textsOf, hs'])
  | .tag i :: rest, h => by
    intro s' hs'
    simp [modifyLastText, textsOf] at hs'
    have := Good.modifyLast seen rest (fun x hx => h x (by simp [textsOf] at hx ⊢; exact hx))
    exact this s' (by simpa [textsOf] using hs')

theorem Good.mono {seen seen' : List String} {o : List Item} (h : Good seen o)
    (hs : ∀ x ∈ seen, x ∈ seen') : Good seen' o := by
  intro s' hs'
  obtain ⟨s, hs1, hw⟩ := h s' hs'
  exact ⟨s, hs s hs1, hw⟩

theorem good_step_text (seen : List String) (st : TrimState) (s : String) (h : Good seen st.out) :
    Good (seen ++ [s]) (st.step (.text s)).out := by
  have hw : WsInfix s.toList (if st.strip = true then trimLeading s else s).toList := by
    by_cases hst : st.strip = true
    · simp only [hst, ite_true]; exact wsInfix_trimLeading s
    · simp only [hst, ite_false]; exact WsInfix.refl _
  simp only [TrimState.step]
  generalize (if st.strip = true then trimLeading s else s) = s' at hw ⊢
  intro s'' hs''
  split at hs''
  · obtain ⟨t, ht, hw'⟩ := h s'' hs''
    exact ⟨t, by simp [ht], hw'⟩
  · simp only [textsOf, List.filterMap_cons] at hs''
    simp at hs''
    rcases hs'' with rfl | hs''
    · exact ⟨s, by simp, hw⟩
    · obtain ⟨t, ht, hw'⟩ := h s'' (by simpa [textsOf] using hs'')
      exact ⟨t, by simp [ht], hw'⟩

theorem good_step_tag (seen : List String) (st : TrimState) (l r : Bool) (i : List Char)
    (h : Good seen st.out) : Good seen (st.step (.tag l r i)).out := by
  have h1 : Good seen (if l = true then modifyLastText trimTrailing st.out else st.out) := by
    by_cases hl : l = true
    · simp only [hl, ite_true]; exact Good.modifyLast seen _ h
    · simp only [hl, ite_false]; exact h
  simp only [TrimState.step]
  split
  · exact h1
  · intro s' hs'
    simp only [textsOf, List.filterMap_cons] at hs'
    exact h1 s' (by simpa [textsOf] using hs')

theorem good_fold : ∀ (toks : List Tok) (st : TrimState) (seen : List String),
    Good seen st.out → Good (seen ++ tokTexts toks) (toks.foldl TrimState.step st).out
  | [], st, seen, h => by simpa [tokTexts] using h
  | .text s :: rest, st, seen, h => by
    rw [List.foldl_cons]
    have := good_fold rest (st.step (.text s)) (seen ++ [s]) (good_step_text seen st s h)
    simpa [tokTexts, List.append_assoc] using this
  | .tag l r i :: rest, st, seen, h => by
    rw [List.foldl_cons]
    have := good_fold rest (st.step (.tag l r i)) seen (good_step_tag seen st l r i h)
    simpa [tokTexts] using this

/-- `applyTrim` が出力するテキストは、どれも、入力のテキストのどれかから、前後の空白だけを削ったものである。 -/
theorem applyTrim_texts (toks : List Tok) :
    ∀ s' ∈ textsOf (applyTrim toks), ∃ s ∈ tokTexts toks, WsInfix s.toList s'.toList := by
  intro s' hs'
  have h := good_fold toks {} [] (by intro x hx; simp [textsOf] at hx)
  simp only [List.nil_append] at h
  apply h s'
  unfold applyTrim at hs'
  simpa [textsOf, List.filterMap_reverse] using hs'

end Natsuzora
