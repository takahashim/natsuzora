import Natsuzora.Spec.Trim
import Natsuzora.TrimProofs

/-! trim の仕様を、実装（`Lexer.lean` の `applyTrim`、1 回の畳み込み）とは別の形で書く
（`spec/formal.md`）。`spec/spec.md` §4.3 の規則を、そのまま 2 つの走査に分ける。

1. 削る部分（§4.3.1、§4.3.2）：`RightTrimSpec`、`LeftTrimSpec`。実装の関数とは別に、関係で書く。
2. 右 trim の走査（§4.3.2、§4.3.3）：左から右へ。`-]}` の指定は、次のテキストまで持ち越されて、そのテキストに効く。
3. 左 trim の走査（§4.3.1、§4.3.3）：右から左へ。`{[-` は、その手前にある、出力されるテキストのうち最後の
   1 つに効く。右 trim で空になったテキストは、出力されない（項目にならない）ので、飛ばされる。
   左 trim で空になったテキストは、出力されたままなので、飛ばされない。

この仕様と `applyTrim` が一致すること（`applyTrim_eq_trimSpec`）を、同じファイルの後半で示す。
`spec.md` は、右 trim で空になったテキストが「最後のテキスト」に数えられるかを書いていない。
この仕様は、「出力されない（数えない）」と決める。実装もそう動くので、`spec.md` §4.3.3 が書くべき規則として、
読み合わせで確かめる。 -/

namespace Natsuzora

/-! ### 削る部分 -/

/-- 仕様の関係が成り立てば、関数の結果と一致する。 -/
theorem rightTrim_of_spec {l t : List Char} (h : RightTrimSpec l t) : trimLeadingL l = t := by
  induction h with
  | blank hs hh => exact trimLeading_blank hs hh
  | lf hs r hh => exact trimLeading_lf hs r hh
  | crlf hs r hh => exact trimLeading_crlf hs r hh
  | cr hs r hh hr => exact trimLeading_cr hs r hh hr
  | keep hs r c hh hc h1 h2 => exact trimLeading_keeps_nonblank hs r c hh hc h1 h2

theorem leftTrim_of_spec {l t : List Char} (h : LeftTrimSpec l t) : trimTrailingL l = t := by
  induction h with
  | blank pre tl hpre hb hh =>
    exact trimTrailing_trims_blank_last_line pre tl hpre hb (fun c hc => hh c hc)
  | keep pre tl hpre hb hnb => exact trimTrailing_keeps_nonblank_last_line pre tl hpre hb hnb

/-- どの入力にも、関数の結果は、仕様の関係を満たす。 -/
theorem rightTrim_spec_total (l : List Char) : RightTrimSpec l (trimLeadingL l) := by
  obtain ⟨hs, rest, hl, hh, hhead⟩ : ∃ hs rest, l = hs ++ rest ∧ (∀ c ∈ hs, isHSpace c = true) ∧
      (∀ y ∈ rest.head?, isHSpace y = false) :=
    ⟨l.takeWhile isHSpace, l.dropWhile isHSpace, (List.takeWhile_append_dropWhile).symm,
      fun c hc => mem_takeWhile_prop hc, dropWhile_head_not isHSpace l⟩
  subst hl
  cases rest with
  | nil =>
    simp only [List.append_nil]
    rw [trimLeading_blank hs hh]
    exact RightTrimSpec.blank hs hh
  | cons c r =>
    have hc : isHSpace c = false := hhead c (by simp)
    by_cases h1 : c = '\n'
    · subst h1
      rw [trimLeading_lf hs r hh]
      exact RightTrimSpec.lf hs r hh
    · by_cases h2 : c = '\r'
      · subst h2
        cases r with
        | nil =>
          rw [trimLeading_cr hs [] hh (by simp)]
          exact RightTrimSpec.cr hs [] hh (by simp)
        | cons d r' =>
          by_cases h3 : d = '\n'
          · subst h3
            rw [trimLeading_crlf hs r' hh]
            exact RightTrimSpec.crlf hs r' hh
          · rw [trimLeading_cr hs (d :: r') hh (by simpa using h3)]
            exact RightTrimSpec.cr hs (d :: r') hh (by simpa using h3)
      · rw [trimLeading_keeps_nonblank hs r c hh hc h1 h2]
        exact RightTrimSpec.keep hs r c hh hc h1 h2

theorem leftTrim_spec_total (l : List Char) : LeftTrimSpec l (trimTrailingL l) := by
  let nb : Char → Bool := fun c => !(c == '\n' || c == '\r')
  obtain ⟨pre, tl, hl, hpre, hbreak⟩ : ∃ pre tl, l = pre ++ tl ∧
      (pre = [] ∨ ∃ pre' b, pre = pre' ++ [b] ∧ (b = '\n' ∨ b = '\r')) ∧
      (∀ c ∈ tl, c ≠ '\n' ∧ c ≠ '\r') := by
    refine ⟨(l.reverse.dropWhile nb).reverse, (l.reverse.takeWhile nb).reverse, ?_, ?_, ?_⟩
    · rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
    · cases hd : l.reverse.dropWhile nb with
      | nil => exact Or.inl (by simp)
      | cons b rest =>
        have hb := dropWhile_head_not nb l.reverse b (by simp [hd])
        refine Or.inr ⟨rest.reverse, b, by simp, ?_⟩
        simp only [nb, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] at hb
        exact hb
    · intro c hc
      have := mem_takeWhile_prop (List.mem_reverse.mp hc)
      simp only [nb, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
      exact ⟨this.1, this.2⟩
  subst hl
  by_cases hb : ∀ c ∈ tl, isHSpace c = true
  · rw [trimTrailing_trims_blank_last_line pre tl hpre hbreak hb]
    exact LeftTrimSpec.blank pre tl hpre hbreak hb
  · have hnb : ∃ c ∈ tl, isHSpace c = false := by
      obtain ⟨c, hc⟩ := Classical.not_forall.mp hb
      obtain ⟨hmem, hne⟩ := Classical.not_imp.mp hc
      exact ⟨c, hmem, by simpa using hne⟩
    rw [trimTrailing_keeps_nonblank_last_line pre tl hpre hbreak hnb]
    exact LeftTrimSpec.keep pre tl hpre hbreak hnb

theorem rightTrim_iff (l t : List Char) : trimLeadingL l = t ↔ RightTrimSpec l t :=
  ⟨fun h => h ▸ rightTrim_spec_total l, rightTrim_of_spec⟩

theorem leftTrim_iff (l t : List Char) : trimTrailingL l = t ↔ LeftTrimSpec l t :=
  ⟨fun h => h ▸ leftTrim_spec_total l, leftTrim_of_spec⟩

/-- 仕様の結果に、もう一度左 trim を行っても、変わらない。 -/
theorem trimTrailingL_of_spec {l t : List Char} (h : LeftTrimSpec l t) : trimTrailingL t = t := by
  induction h with
  | blank pre tl hpre hb hh =>
    have := trimTrailing_trims_blank_last_line pre [] hpre (by simp) (by simp)
    simpa using this
  | keep pre tl hpre hb hnb => exact trimTrailing_keeps_nonblank_last_line pre tl hpre hb hnb

/-- 左 trim は、2 回行っても、1 回と同じである。 -/
theorem trimTrailingL_idem (l : List Char) : trimTrailingL (trimTrailingL l) = trimTrailingL l :=
  trimTrailingL_of_spec (leftTrim_spec_total l)

/-! ### 全体：2 つの走査 -/

/-- 右 trim の走査（左から右へ、§4.3.2、§4.3.3）。`strip` は、「`-]}` の指定が、まだテキストに
適用されずに残っている」。タグ（コメントを含む）をまたいで持ち越され、次のテキストが現れると、適用されて消える。 -/
def rightPass : Bool → List Tok → List RTok
  | _, [] => []
  | strip, .text s :: rest => .text (if strip then trimLeading s else s) :: rightPass false rest
  | strip, .tag l r inner :: rest => .tag l inner :: rightPass (strip || r) rest

/-- 走査を終えたときの `strip`（次のテキストに持ち越される右 trim の指定）。 -/
def rightFlag : Bool → List Tok → Bool
  | strip, [] => strip
  | _, .text _ :: rest => rightFlag false rest
  | strip, .tag _ r _ :: rest => rightFlag (strip || r) rest

/-- コメント（内側が `%` で始まるタグ）は、項目にならない。 -/
def isCommentInner (inner : List Char) : Bool := inner.head? == some '%'

/-- 左 trim の走査（右から左へ、§4.3.1、§4.3.3）。入力は、右端が先頭の列。`p` は、「手前の、
出力されるテキストに左 trim を行う指定が、右にある」。結果は、右端が先頭の項目の列。

- タグの `{[-` は、`p` を立てる。コメントは項目にならない。
- 右 trim で空になったテキストは、出力されない（項目にならず、`p` もそのまま残って、さらに手前のテキストに効く）。
- 空でないテキストは、`p` が立っていれば、左 trim を受けて、`p` を消す。左 trim で空になっても、項目として残る。 -/
def leftRev : Bool → List RTok → List Item
  | _, [] => []
  | p, .tag l inner :: rest =>
    (if isCommentInner inner then [] else [Item.tag inner]) ++ leftRev (p || l) rest
  | p, .text s :: rest =>
    if s = "" then leftRev p rest
    else Item.text (if p then trimTrailing s else s) :: leftRev false rest

/-- trim の仕様：右 trim の走査のあと、左 trim の走査を行う。 -/
def trimSpec (toks : List Tok) : List Item :=
  (leftRev false (rightPass false toks).reverse).reverse

/-! ### `applyTrim` との一致 -/

theorem trimTrailing_idem (s : String) : trimTrailing (trimTrailing s) = trimTrailing s := by
  simp [trimTrailing, String.toList_ofList, trimTrailingL_idem]

theorem modifyLastText_tagItems (f : String → String) (inner : List Char) (rest : List Item) :
    modifyLastText f ((if isCommentInner inner then [] else [Item.tag inner]) ++ rest) =
      (if isCommentInner inner then [] else [Item.tag inner]) ++ modifyLastText f rest := by
  by_cases h : isCommentInner inner = true <;> simp [h, modifyLastText]

/-- 左 trim の指定が立っていても、最初に出力されるテキストは、すでに左 trim 済みである。 -/
theorem leftRev_true_idem : ∀ X : List RTok,
    modifyLastText trimTrailing (leftRev true X) = leftRev true X
  | [] => rfl
  | .tag l inner :: R => by
    simp only [leftRev, Bool.true_or]
    rw [modifyLastText_tagItems, leftRev_true_idem R]
  | .text s :: R => by
    by_cases h : s = ""
    · simp only [leftRev, h, ite_true]
      exact leftRev_true_idem R
    · simp [leftRev, h, modifyLastText, trimTrailing_idem]

/-- 左 trim の指定が立っていれば、出力されるテキストの最後の 1 つ（右端の側の先頭）が、左 trim を受ける。 -/
theorem leftRev_true : ∀ X : List RTok,
    leftRev true X = modifyLastText trimTrailing (leftRev false X)
  | [] => rfl
  | .tag l inner :: R => by
    simp only [leftRev, Bool.true_or, Bool.false_or]
    rw [modifyLastText_tagItems]
    cases l with
    | false => rw [leftRev_true R]
    | true => rw [leftRev_true_idem R]
  | .text s :: R => by
    by_cases h : s = ""
    · simp only [leftRev, h, ite_true]
      exact leftRev_true R
    · simp [leftRev, h, modifyLastText]

/-- 右 trim の走査を終えたあとの、トークン 1 つ分。 -/
def rtOf (strip : Bool) : Tok → RTok
  | .text x => .text (if strip then trimLeading x else x)
  | .tag l _ inner => .tag l inner

def flagStep (f : Bool) : Tok → Bool
  | .text _ => false
  | .tag _ r _ => f || r

theorem rightPass_snoc (t : Tok) : ∀ (P : List Tok) (s : Bool),
    rightPass s (P ++ [t]) = rightPass s P ++ [rtOf (rightFlag s P) t] ∧
    rightFlag s (P ++ [t]) = flagStep (rightFlag s P) t
  | [], s => by cases t <;> simp [rightPass, rightFlag, rtOf, flagStep] <;> rfl
  | x :: P, s => by
    cases x with
    | text x' =>
      have := rightPass_snoc t P false
      simp only [List.cons_append, rightPass, rightFlag]
      exact ⟨by rw [this.1], this.2⟩
    | tag l r inner =>
      have := rightPass_snoc t P (s || r)
      simp only [List.cons_append, rightPass, rightFlag]
      exact ⟨by rw [this.1], this.2⟩

/-- 畳み込みの途中の状態は、仕様の走査の結果と一致する。 -/
theorem fold_inv : ∀ (n : Nat) (toks : List Tok), toks.length = n →
    (toks.foldl TrimState.step {}).out = leftRev false (rightPass false toks).reverse ∧
    (toks.foldl TrimState.step {}).strip = rightFlag false toks := by
  intro n
  induction n with
  | zero =>
    intro toks h
    have : toks = [] := List.eq_nil_of_length_eq_zero h
    subst this
    simp [rightPass, rightFlag, leftRev]
  | succ n ih =>
    intro toks h
    obtain ⟨P, t, rfl⟩ : ∃ P t, toks = P ++ [t] := by
      rcases List.eq_nil_or_concat toks with h0 | ⟨P, t, h0⟩
      · subst h0; simp at h
      · exact ⟨P, t, by simpa [List.concat_eq_append] using h0⟩
    have hlen : P.length = n := by simpa using h
    obtain ⟨hout, hstrip⟩ := ih P hlen
    obtain ⟨hp, hf⟩ := rightPass_snoc t P false
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hp, hf]
    generalize P.foldl TrimState.step {} = st at hout hstrip ⊢
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    cases t with
    | text s =>
      simp only [TrimState.step, rtOf, flagStep, leftRev, hstrip, hout, Bool.false_eq_true, ite_false,
        and_true]
      generalize (if rightFlag false P = true then trimLeading s else s) = s'
      by_cases h : s' = ""
      · subst h; simp
      · have : s'.isEmpty = false := by simpa [String.isEmpty_iff] using h
        simp [h, this]
    | tag l r inner =>
      simp only [TrimState.step, rtOf, flagStep, hstrip, hout, isCommentInner, leftRev]
      refine ⟨?_, by simp [Bool.or_comm]⟩
      by_cases hc : (inner.head? == some '%') = true
      · cases l
        · simp [hc]
        · simp [hc, leftRev_true]
      · cases l
        · simp [hc]
        · simp [hc, leftRev_true]

/-- trim の実装（`applyTrim`、1 回の畳み込み）は、仕様（2 つの走査）と、すべての入力で一致する。 -/
theorem applyTrim_eq_trimSpec (toks : List Tok) : applyTrim toks = trimSpec toks := by
  unfold applyTrim trimSpec
  rw [(fold_inv toks.length toks rfl).1]

/-! ### 仕様そのものの例（`spec.md` §4.3）

`applyTrim` の例（`TrimProofs.lean`）と同じ入力で、仕様が同じ結果を与える。仕様を読む人が、規則を例で確かめられる。 -/

example : trimSpec [Tok.text "line1\n  ", Tok.tag true false ['x']] =
    [Item.text "line1\n", Item.tag ['x']] := rfl

example : trimSpec [Tok.tag false true ['x'], Tok.text "  \nafter"] =
    [Item.tag ['x'], Item.text "after"] := rfl

/-- 左 trim は、間のコメントをまたいで、手前のテキストに効く。 -/
example : trimSpec [Tok.text "a\n ", Tok.tag false false ['%', ' ', 'c'], Tok.tag true false ['x']] =
    [Item.text "a\n", Item.tag ['x']] := rfl

/-- 右 trim の指定は、間のコメントをまたいで、次のテキストに効く。 -/
example : trimSpec [Tok.tag false true ['x'], Tok.tag false false ['%', ' ', 'c'], Tok.text "  \nb"] =
    [Item.tag ['x'], Item.text "b"] := rfl

/-- 右 trim で空になったテキストは、出力されず、その後ろの左 trim は、さらに手前のテキストに効く。 -/
example : trimSpec [Tok.text "x\n  ", Tok.tag false true ['a'], Tok.text "  \n", Tok.tag true false ['b']] =
    [Item.text "x\n", Item.tag ['a'], Item.tag ['b']] := rfl

/-- 左 trim で空になったテキストは、出力されたままで、あとの左 trim は、そこで止まる。 -/
example : trimSpec [Tok.text "x\n", Tok.tag true false ['a'], Tok.text "  ", Tok.tag true false ['b']] =
    [Item.text "x\n", Item.tag ['a'], Item.text "", Item.tag ['b']] := rfl


/-! ### 関係で書いた走査と、関数の一致 -/

theorem rightScan_iff (toks : List Tok) : ∀ (b : Bool) (rt : List RTok),
    RightScan b toks rt ↔ rt = rightPass b toks := by
  induction toks with
  | nil =>
    intro b rt
    constructor
    · intro h; cases h; rfl
    · intro h; subst h; exact RightScan.nil b
  | cons t rest ih =>
    intro b rt
    cases t with
    | text s =>
      cases b with
      | false =>
        constructor
        · intro h
          cases h with
          | text_plain _ _ out h' => simp [rightPass, (ih false out).mp h']
        · intro h; subst h
          exact RightScan.text_plain s rest _ ((ih false _).mpr rfl)
      | true =>
        constructor
        · intro h
          cases h with
          | text_strip _ t _ out hrt h' =>
            have := (rightTrim_iff _ _).mpr hrt
            simp [rightPass, trimLeading, this, (ih false out).mp h']
        · intro h; subst h
          have hr : RightTrimSpec s.toList (trimLeadingL s.toList) :=
            (rightTrim_iff _ _).mp rfl
          have := RightScan.text_strip s _ rest _ hr ((ih false _).mpr rfl)
          simpa [rightPass, trimLeading] using this
    | tag l r inner =>
      constructor
      · intro h
        cases h with
        | tag _ _ _ _ _ out h' => simp [rightPass, (ih _ out).mp h']
      · intro h; subst h
        exact RightScan.tag b l r inner rest _ ((ih _ _).mpr rfl)

theorem isCommentTag_iff (inner : List Char) : IsCommentTag inner ↔ isCommentInner inner = true := by
  simp [IsCommentTag, isCommentInner]

theorem leftScan_iff (rts : List RTok) : ∀ (p : Bool) (out : List Item),
    LeftScan p rts out ↔ out = leftRev p rts := by
  induction rts with
  | nil =>
    intro p out
    constructor
    · intro h; cases h; rfl
    · intro h; subst h; exact LeftScan.nil p
  | cons t rest ih =>
    intro p out
    cases t with
    | tag l inner =>
      by_cases hc : isCommentInner inner = true
      · constructor
        · intro h
          cases h with
          | tag_comment _ _ _ _ out h1 h2 => simp [leftRev, hc, (ih _ out).mp h2]
          | tag_item _ _ _ _ out h1 h2 => exact absurd ((isCommentTag_iff _).mpr hc) h1
        · intro h; subst h
          simp only [leftRev, hc, ite_true, List.nil_append]
          exact LeftScan.tag_comment p l inner rest _ ((isCommentTag_iff _).mpr hc) ((ih _ _).mpr rfl)
      · constructor
        · intro h
          cases h with
          | tag_comment _ _ _ _ out h1 h2 => exact absurd ((isCommentTag_iff _).mp h1) hc
          | tag_item _ _ _ _ out h1 h2 => simp [leftRev, hc, (ih _ out).mp h2]
        · intro h; subst h
          simp only [leftRev, hc]
          exact LeftScan.tag_item p l inner rest _ (fun h => hc ((isCommentTag_iff _).mp h)) ((ih _ _).mpr rfl)
    | text s =>
      by_cases hs : s = ""
      · subst hs
        constructor
        · intro h
          cases h with
          | text_empty _ _ out h' => simp [leftRev, (ih p out).mp h']
          | text_plain _ _ out hne _ => exact absurd rfl hne
          | text_trim _ _ _ out hne _ _ => exact absurd rfl hne
        · intro h; subst h
          simp only [leftRev, ite_true]
          exact LeftScan.text_empty p rest _ ((ih _ _).mpr rfl)
      · cases p with
        | false =>
          constructor
          · intro h
            cases h with
            | text_empty _ _ out h' => exact absurd rfl hs
            | text_plain _ _ out _ h' => simp [leftRev, hs, (ih false out).mp h']
          · intro h; subst h
            simp only [leftRev, hs, ite_false, Bool.false_eq_true]
            exact LeftScan.text_plain s rest _ hs ((ih _ _).mpr rfl)
        | true =>
          constructor
          · intro h
            cases h with
            | text_empty _ _ out h' => exact absurd rfl hs
            | text_trim _ t _ out _ hlt h' =>
              have := (leftTrim_iff _ _).mpr hlt
              simp [leftRev, hs, trimTrailing, this, (ih false out).mp h']
          · intro h; subst h
            have hl : LeftTrimSpec s.toList (trimTrailingL s.toList) := (leftTrim_iff _ _).mp rfl
            have := LeftScan.text_trim s _ rest _ hs hl ((ih false _).mpr rfl)
            simpa [leftRev, hs, trimTrailing] using this

/-- trim の関係による仕様と、関数による仕様は、一致する。 -/
theorem trimRel_iff (toks : List Tok) (items : List Item) :
    TrimRel toks items ↔ items = trimSpec toks := by
  unfold TrimRel trimSpec
  constructor
  · rintro ⟨rt, rev, h1, h2, rfl⟩
    obtain rfl := (rightScan_iff _ _ _).mp h1
    rw [(leftScan_iff _ _ _).mp h2]
  · intro h
    exact ⟨_, _, (rightScan_iff _ _ _).mpr rfl, (leftScan_iff _ _ _).mpr rfl, h⟩

end Natsuzora
