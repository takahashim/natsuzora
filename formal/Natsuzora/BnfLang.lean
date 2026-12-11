import Natsuzora.Spec.Bnf
import Natsuzora.Spec.Grammar
import Natsuzora.Spec.Lex

/-! 文法の値（`Spec/Bnf.lean`）の規則が表す言語と、字句、タグ、構文の定義（`Spec/Grammar.lean`、`Spec/Lex.lean`）の一致。

規則ごとに、`Matches (.ref 規則名) w ↔ ...` を示す。`bnf.md` の規則と `TagGram` などの対応は、これで機械的に確かめられる。 -/

namespace Natsuzora

/-- 規則の本体を、補助関数（`Bnf.t`、`Bnf.r`、`Bnf.s`、`Bnf.a`）を開いて書く。 -/
macro "unfold_rule" : tactic => `(tactic| dsimp only [Bnf.a, Bnf.r, Bnf.s, Bnf.t])

/-! ### `Matches` の逆転 -/

theorem matches_lit {s : String} {w : List Char} : Matches (.lit s) w ↔ w = s.toList := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact Matches.lit s

theorem matches_ref {n : String} {w : List Char} :
    Matches (.ref n) w ↔ ∃ e, Bnf.lookup n = some e ∧ Matches e w := by
  constructor
  · intro h; cases h with | ref _ e _ hl hm => exact ⟨e, hl, hm⟩
  · rintro ⟨e, hl, hm⟩; exact Matches.ref n e w hl hm

/-- 規則の本体が分かっているとき。 -/
theorem matches_rule {n : String} {e : Ex} (h : Bnf.lookup n = some e) {w : List Char} :
    Matches (.ref n) w ↔ Matches e w := by
  rw [matches_ref]
  constructor
  · rintro ⟨e', hl, hm⟩; rw [h] at hl; cases hl; exact hm
  · intro hm; exact ⟨e, h, hm⟩

theorem matches_opt {e : Ex} {w : List Char} : Matches (.opt e) w ↔ w = [] ∨ Matches e w := by
  constructor
  · intro h; cases h with
    | opt_none => exact Or.inl rfl
    | opt_some _ _ hm => exact Or.inr hm
  · rintro (rfl | hm)
    · exact Matches.opt_none e
    · exact Matches.opt_some e w hm

theorem matches_alt {es : List Ex} {w : List Char} :
    Matches (.alt es) w ↔ ∃ e ∈ es, Matches e w := by
  constructor
  · intro h; cases h with | alt _ e _ hmem hm => exact ⟨e, hmem, hm⟩
  · rintro ⟨e, hmem, hm⟩; exact Matches.alt es e w hmem hm

theorem matches_seq_nil {w : List Char} : Matches (.seq []) w ↔ w = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact Matches.seq_nil

theorem matches_seq_cons {e : Ex} {es : List Ex} {w : List Char} :
    Matches (.seq (e :: es)) w ↔ ∃ w1 w2, w = w1 ++ w2 ∧ Matches e w1 ∧ Matches (.seq es) w2 := by
  constructor
  · intro h; cases h with | seq_cons _ _ w1 w2 h1 h2 => exact ⟨w1, w2, rfl, h1, h2⟩
  · rintro ⟨w1, w2, rfl, h1, h2⟩; exact Matches.seq_cons e es w1 w2 h1 h2

theorem matches_range {lo hi : Char} {w : List Char} :
    Matches (.range lo hi) w ↔ ∃ c, w = [c] ∧ lo ≤ c ∧ c ≤ hi := by
  constructor
  · intro h; cases h with | range _ _ c h1 h2 => exact ⟨c, rfl, h1, h2⟩
  · rintro ⟨c, rfl, h1, h2⟩; exact Matches.range lo hi c h1 h2

theorem matches_not {s : String} {w : List Char} :
    Matches (.notContaining s) w ↔ ∀ p q, w ≠ p ++ s.toList ++ q := by
  constructor
  · intro h; cases h with | notContaining _ _ hn => exact hn
  · intro hn; exact Matches.notContaining s w hn

theorem matches_minus {e : Ex} {r : String} {w : List Char} :
    Matches (.minus e r) w ↔
      Matches e w ∧ ∃ body, Bnf.lookup r = some body ∧ String.ofList w ∉ Bnf.words body := by
  constructor
  · intro h; cases h with | minus _ _ _ body hm hl hw => exact ⟨hm, body, hl, hw⟩
  · rintro ⟨hm, body, hl, hw⟩; exact Matches.minus e r w body hm hl hw

theorem star_inv {x : Ex} {w : List Char} (h : Matches x w) :
    ∀ e, x = .star e → ∃ ws : List (List Char), w = ws.flatten ∧ ∀ y ∈ ws, Matches e y := by
  induction h with
  | star_nil e' => intro e he; cases he; exact ⟨[], rfl, by simp⟩
  | star_cons e' w1 w2 h1 h2 _ ih2 =>
    intro e he; cases he
    obtain ⟨ws, hw, hall⟩ := ih2 _ rfl
    refine ⟨w1 :: ws, by simp [hw], ?_⟩
    intro y hy
    simp at hy
    rcases hy with rfl | hy
    · exact h1
    · exact hall y hy
  | _ => intro e he; cases he

/-- `e*` に合う文字列は、`e` に合う文字列の連結。 -/
theorem matches_star {e : Ex} {w : List Char} :
    Matches (.star e) w ↔ ∃ ws : List (List Char), w = ws.flatten ∧ ∀ y ∈ ws, Matches e y := by
  constructor
  · intro h; exact star_inv h e rfl
  · rintro ⟨ws, rfl, hall⟩
    induction ws with
    | nil => exact Matches.star_nil e
    | cons y ys ih =>
      simp only [List.flatten_cons]
      exact Matches.star_cons e y _ (hall y (by simp)) (ih (fun z hz => hall z (by simp [hz])))

/-- `e+` に合う文字列は、空でない列の連結。 -/
theorem matches_plus {e : Ex} {w : List Char} :
    Matches (.plus e) w ↔
      ∃ (y : List Char) (ys : List (List Char)), w = y ++ ys.flatten ∧ Matches e y ∧ ∀ z ∈ ys, Matches e z := by
  constructor
  · intro h; cases h with
    | plus _ w1 w2 h1 h2 =>
      obtain ⟨ws, hw, hall⟩ := matches_star.mp h2
      exact ⟨w1, ws, by rw [hw], h1, hall⟩
  · rintro ⟨y, ys, rfl, h1, hall⟩
    exact Matches.plus e y _ h1 (matches_star.mpr ⟨ys, rfl, hall⟩)

/-! ### 1 文字の集合 -/

theorem flatten_singletons (cs : List Char) : (cs.map (fun d => [d])).flatten = cs := by
  induction cs with
  | nil => rfl
  | cons c t ih => simp [ih]

/-- 1 文字ずつの選択（`P` に合う文字）の、0 回以上の繰り返し。 -/
theorem star_chars {e : Ex} {P : Char → Prop} (he : ∀ y, Matches e y ↔ ∃ c, y = [c] ∧ P c)
    {w : List Char} : Matches (.star e) w ↔ ∀ c ∈ w, P c := by
  rw [matches_star]
  constructor
  · rintro ⟨ws, rfl, hall⟩ c hc
    simp only [List.mem_flatten] at hc
    obtain ⟨y, hy, hcy⟩ := hc
    obtain ⟨d, rfl, hd⟩ := (he y).mp (hall y hy)
    simp at hcy; subst hcy; exact hd
  · intro hall
    refine ⟨w.map (fun c => [c]), by simp [flatten_singletons], ?_⟩
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact (he _).mpr ⟨c, rfl, hall c hc⟩

theorem plus_chars {e : Ex} {P : Char → Prop} (he : ∀ y, Matches e y ↔ ∃ c, y = [c] ∧ P c)
    {w : List Char} : Matches (.plus e) w ↔ w ≠ [] ∧ ∀ c ∈ w, P c := by
  rw [matches_plus]
  constructor
  · rintro ⟨y, ys, rfl, h1, hall⟩
    obtain ⟨c, rfl, hc⟩ := (he y).mp h1
    refine ⟨by simp, ?_⟩
    have := (star_chars he (w := ys.flatten)).mp (matches_star.mpr ⟨ys, rfl, hall⟩)
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · simp at hd; subst hd; exact hc
    · exact this d hd
  · rintro ⟨hne, hall⟩
    cases w with
    | nil => exact absurd rfl hne
    | cons c cs =>
      refine ⟨[c], cs.map (fun d => [d]), by simp [flatten_singletons], (he _).mpr ⟨c, rfl, hall c (by simp)⟩, ?_⟩
      intro z hz
      simp only [List.mem_map] at hz
      obtain ⟨d, hd, rfl⟩ := hz
      exact (he _).mpr ⟨d, rfl, hall d (by simp [hd])⟩

theorem opt_chars {e : Ex} {P : Char → Prop} (he : ∀ y, Matches e y ↔ ∃ c, y = [c] ∧ P c)
    {w : List Char} : Matches (.opt (.plus e)) w ↔ ∀ c ∈ w, P c := by
  rw [matches_opt, plus_chars he]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · simp
    · exact h
  · intro h
    by_cases hw : w = []
    · exact Or.inl hw
    · exact Or.inr ⟨hw, h⟩

theorem alt_lits_chars {cs : List Char} {w : List Char} :
    Matches (.alt (cs.map fun c => Ex.lit (String.singleton c))) w ↔ ∃ c, w = [c] ∧ c ∈ cs := by
  rw [matches_alt]
  constructor
  · rintro ⟨e, hmem, hm⟩
    simp only [List.mem_map] at hmem
    obtain ⟨c, hc, rfl⟩ := hmem
    rw [matches_lit] at hm
    exact ⟨c, by simpa [String.toList_singleton] using hm, hc⟩
  · rintro ⟨c, rfl, hc⟩
    exact ⟨Ex.lit (String.singleton c), List.mem_map.mpr ⟨c, hc, rfl⟩, by rw [matches_lit]; simp⟩

/-! ### 字句規則：空白、識別子、予約語 -/

theorem ws_char (y : List Char) :
    Matches (.alt [Ex.lit " ", Ex.lit "\t", Ex.lit "\r", Ex.lit "\n"]) y ↔
      ∃ c, y = [c] ∧ isWs c = true := by
  have h : (Ex.alt [Ex.lit " ", Ex.lit "\t", Ex.lit "\r", Ex.lit "\n"]) =
      Ex.alt ([' ', '\t', '\r', '\n'].map fun c => Ex.lit (String.singleton c)) := rfl
  rw [h, alt_lits_chars]
  constructor
  · rintro ⟨c, rfl, hc⟩
    refine ⟨c, rfl, ?_⟩
    simp at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  · rintro ⟨c, rfl, hc⟩
    refine ⟨c, rfl, ?_⟩
    simp [isWs] at hc
    simp
    rcases hc with ((h | h) | h) | h <;> simp [h]

/-- `WS` は、空でない空白の列（`IsWsPlus`）。 -/
theorem rule_WS (w : List Char) : Matches (.ref "WS") w ↔ IsWsPlus w := by
  rw [matches_rule (n := "WS") rfl]
  exact plus_chars ws_char

/-- `WS?` は、空白の列（`IsWsOpt`、空を含む）。 -/
theorem rule_WS_opt (w : List Char) : Matches (.opt (.ref "WS")) w ↔ IsWsOpt w := by
  rw [matches_opt, rule_WS]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · intro c hc; simp at hc
    · exact h
  · intro h
    by_cases hw : w = []
    · exact Or.inl hw
    · exact Or.inr ⟨hw, h⟩

theorem rule_IDENT_START (w : List Char) :
    Matches (.ref "IDENT_START") w ↔ ∃ c, w = [c] ∧ isAlpha c = true := by
  rw [matches_rule (n := "IDENT_START") rfl]
  unfold_rule
  rw [matches_alt]
  constructor
  · rintro ⟨e, hmem, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · obtain ⟨c, rfl, h1, h2⟩ := matches_range.mp hm
      exact ⟨c, rfl, by simp [isAlpha, h1, h2]⟩
    · obtain ⟨c, rfl, h1, h2⟩ := matches_range.mp hm
      exact ⟨c, rfl, by simp [isAlpha, h1, h2]⟩
  · rintro ⟨c, rfl, hc⟩
    simp only [isAlpha, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, by simp, matches_range.mpr ⟨c, rfl, h1, h2⟩⟩
    · exact ⟨_, by simp, matches_range.mpr ⟨c, rfl, h1, h2⟩⟩

theorem rule_IDENT_CONT (w : List Char) :
    Matches (.ref "IDENT_CONT") w ↔ ∃ c, w = [c] ∧ isIdChar c = true := by
  rw [matches_rule (n := "IDENT_CONT") rfl]
  unfold_rule
  rw [matches_alt]
  constructor
  · rintro ⟨e, hmem, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · obtain ⟨c, rfl, hc⟩ := (rule_IDENT_START _).mp hm
      exact ⟨c, rfl, by simp [isIdChar, hc]⟩
    · obtain ⟨c, rfl, h1, h2⟩ := matches_range.mp hm
      exact ⟨c, rfl, by simp [isIdChar, h1, h2]⟩
    · have := matches_lit.mp hm
      simp at this; subst this
      exact ⟨_, rfl, by decide⟩
  · rintro ⟨c, rfl, hc⟩
    simp only [isIdChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with (ha | ⟨h1, h2⟩) | h
    · exact ⟨_, by simp, (rule_IDENT_START _).mpr ⟨c, rfl, by simpa [isAlpha] using ha⟩⟩
    · exact ⟨_, by simp, matches_range.mpr ⟨c, rfl, h1, h2⟩⟩
    · exact ⟨Ex.lit "_", by simp, matches_lit.mpr (by simp at h; subst h; rfl)⟩

/-! ### 連接の逆転 -/

/-- 式の列に、前から順に合う。 -/
def SeqM : List Ex → List Char → Prop
  | [], w => w = []
  | e :: es, w => ∃ w1 w2, w = w1 ++ w2 ∧ Matches e w1 ∧ SeqM es w2

theorem matches_seq {es : List Ex} {w : List Char} : Matches (.seq es) w ↔ SeqM es w := by
  induction es generalizing w with
  | nil => exact matches_seq_nil
  | cons e es ih =>
    rw [matches_seq_cons]
    simp only [SeqM, ih]

/-! ### 識別子 -/

theorem seg_expr (w : List Char) :
    Matches (.seq [.ref "IDENT_START", .star (.ref "IDENT_CONT")]) w ↔ IsNameSeg w := by
  rw [matches_seq]
  simp only [SeqM]
  constructor
  · rintro ⟨w1, w2, rfl, h1, w3, w4, rfl, h3, rfl⟩
    obtain ⟨c, rfl, hc⟩ := (rule_IDENT_START _).mp h1
    exact ⟨c, w3, by simp, hc, (star_chars rule_IDENT_CONT).mp h3⟩
  · rintro ⟨c, r, rfl, hc, hr⟩
    exact ⟨[c], r, rfl, (rule_IDENT_START _).mpr ⟨c, rfl, hc⟩, r, [], by simp,
      (star_chars rule_IDENT_CONT).mpr hr, rfl⟩

theorem rule_NAME_SEGMENT (w : List Char) : Matches (.ref "NAME_SEGMENT") w ↔ IsNameSeg w := by
  rw [matches_rule (n := "NAME_SEGMENT") rfl]
  unfold_rule
  exact seg_expr w

/-- 予約語の規則が除く語は、`reserved` と同じ。 -/
theorem words_reserved (body : Ex) (hl : Bnf.lookup "RESERVED" = some body) :
    Bnf.words body = reserved := by
  have key : (Bnf.lookup "RESERVED").elim [] Bnf.words = reserved := rfl
  rw [hl] at key
  exact key

theorem rule_IDENT (w : List Char) : Matches (.ref "IDENT") w ↔ IsIdent w := by
  rw [matches_rule (n := "IDENT") rfl]
  unfold_rule
  rw [matches_minus, seg_expr]
  constructor
  · rintro ⟨h1, body, hl, hw⟩
    rw [words_reserved body hl] at hw
    exact ⟨h1, hw⟩
  · rintro ⟨h1, hw⟩
    refine ⟨h1, _, rfl, ?_⟩
    rw [words_reserved _ rfl]
    exact hw

/-! ### パス、修飾子、include 名 -/

theorem rule_lit {n : String} {s : String} (h : Bnf.lookup n = some (.lit s)) {w : List Char} :
    Matches (.ref n) w ↔ w = s.toList := by
  rw [matches_rule h, matches_lit]

theorem rule_DOT (w : List Char) : Matches (.ref "DOT") w ↔ w = ['.'] :=
  (rule_lit (n := "DOT") (s := ".") rfl).trans Iff.rfl
theorem rule_SLASH (w : List Char) : Matches (.ref "SLASH") w ↔ w = ['/'] :=
  (rule_lit (n := "SLASH") (s := "/") rfl).trans Iff.rfl
theorem rule_EQUAL (w : List Char) : Matches (.ref "EQUAL") w ↔ w = ['='] :=
  (rule_lit (n := "EQUAL") (s := "=") rfl).trans Iff.rfl
theorem rule_QUESTION (w : List Char) : Matches (.ref "QUESTION") w ↔ w = ['?'] :=
  (rule_lit (n := "QUESTION") (s := "?") rfl).trans Iff.rfl
theorem rule_EXCLAIM (w : List Char) : Matches (.ref "EXCLAIM") w ↔ w = ['!'] :=
  (rule_lit (n := "EXCLAIM") (s := "!") rfl).trans Iff.rfl

theorem dot_ident (y : List Char) :
    Matches (.seq [.ref "DOT", .ref "IDENT"]) y ↔ ∃ id, y = '.' :: id ∧ IsIdent id := by
  rw [matches_seq]; simp only [SeqM]
  constructor
  · rintro ⟨a, b, rfl, ha, c, d, rfl, hc, rfl⟩
    rw [rule_DOT] at ha; subst ha
    exact ⟨c, by simp, (rule_IDENT _).mp hc⟩
  · rintro ⟨id, rfl, hid⟩
    exact ⟨['.'], id, rfl, (rule_DOT _).mpr rfl, id, [], by simp, (rule_IDENT _).mpr hid, rfl⟩

theorem slash_seg (y : List Char) :
    Matches (.seq [.ref "SLASH", .ref "NAME_SEGMENT"]) y ↔ ∃ seg, y = '/' :: seg ∧ IsNameSeg seg := by
  rw [matches_seq]; simp only [SeqM]
  constructor
  · rintro ⟨a, b, rfl, ha, c, d, rfl, hc, rfl⟩
    rw [rule_SLASH] at ha; subst ha
    exact ⟨c, by simp, (rule_NAME_SEGMENT _).mp hc⟩
  · rintro ⟨seg, rfl, hseg⟩
    exact ⟨['/'], seg, rfl, (rule_SLASH _).mpr rfl, seg, [], by simp, (rule_NAME_SEGMENT _).mpr hseg, rfl⟩

theorem rule_PATH_form (w : List Char) :
    Matches (.ref "PATH") w ↔ ∃ s ws : _, w = s ++ (ws : List (List Char)).flatten ∧ IsIdent s ∧
      ∀ y ∈ ws, ∃ id, y = '.' :: id ∧ IsIdent id := by
  rw [matches_rule (n := "PATH") rfl]
  unfold_rule
  rw [matches_seq]; simp only [SeqM]
  constructor
  · rintro ⟨w1, w2, rfl, h1, w3, w4, rfl, h3, rfl⟩
    obtain ⟨ws, rfl, hall⟩ := matches_star.mp h3
    exact ⟨w1, ws, by simp, (rule_IDENT _).mp h1, fun y hy => (dot_ident y).mp (hall y hy)⟩
  · rintro ⟨s, ws, rfl, hs, hall⟩
    exact ⟨s, ws.flatten, rfl, (rule_IDENT _).mpr hs, ws.flatten, [], by simp,
      matches_star.mpr ⟨ws, rfl, fun y hy => (dot_ident y).mpr (hall y hy)⟩, rfl⟩

theorem path_pieces : ∀ ws : List (List Char), (∀ y ∈ ws, ∃ id, y = '.' :: id ∧ IsIdent id) →
    ∀ s, IsIdent s → ∃ p, PathGram (s ++ ws.flatten) p
  | [], _, s, hs => ⟨_, by simpa using PathGram.one s hs⟩
  | y :: ys, hall, s, hs => by
    obtain ⟨id, rfl, hid⟩ := hall y (by simp)
    obtain ⟨p, hp⟩ := path_pieces ys (fun z hz => hall z (by simp [hz])) id hid
    have := PathGram.cons s (id ++ ys.flatten) p hs hp
    exact ⟨String.ofList s :: p, by simpa [List.append_assoc] using this⟩

theorem pathGram_form {w : List Char} {p : Path} (h : PathGram w p) :
    ∃ s ws : _, w = s ++ (ws : List (List Char)).flatten ∧ IsIdent s ∧
      ∀ y ∈ ws, ∃ id, y = '.' :: id ∧ IsIdent id := by
  induction h with
  | one s hs => exact ⟨s, [], by simp, hs, by simp⟩
  | cons s r p hs _ ih =>
    obtain ⟨s', ws', rfl, hs', hall⟩ := ih
    refine ⟨s, ('.' :: s') :: ws', by simp, hs, ?_⟩
    intro y hy
    simp at hy
    rcases hy with rfl | hy
    · exact ⟨s', rfl, hs'⟩
    · exact hall y hy

/-- `PATH` は、`PathGram` に合うパス。 -/
theorem rule_PATH (w : List Char) : Matches (.ref "PATH") w ↔ ∃ p, PathGram w p := by
  rw [rule_PATH_form]
  constructor
  · rintro ⟨s, ws, rfl, hs, hall⟩
    exact path_pieces ws hall s hs
  · rintro ⟨p, hp⟩
    exact pathGram_form hp

/-- `MODIFIER?` は、`ModGram` に合う（修飾子なしを含む）。 -/
theorem rule_MODIFIER_opt (w : List Char) :
    Matches (.opt (.ref "MODIFIER")) w ↔ ∃ m, ModGram w m := by
  rw [matches_opt, matches_rule (n := "MODIFIER") rfl]
  unfold_rule
  rw [matches_alt]
  constructor
  · rintro (rfl | ⟨e, hmem, hm⟩)
    · exact ⟨_, ModGram.none⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rw [rule_QUESTION] at hm; subst hm; exact ⟨_, ModGram.nullable⟩
      · rw [rule_EXCLAIM] at hm; subst hm; exact ⟨_, ModGram.required⟩
  · rintro ⟨m, hm⟩
    cases hm with
    | none => exact Or.inl rfl
    | nullable => exact Or.inr ⟨_, by simp, (rule_QUESTION _).mpr rfl⟩
    | required => exact Or.inr ⟨_, by simp, (rule_EXCLAIM _).mpr rfl⟩

theorem rule_NAME_form (w : List Char) :
    Matches (.ref "NAME") w ↔ ∃ s ws : _, w = '/' :: (s ++ (ws : List (List Char)).flatten) ∧ IsNameSeg s ∧
      ∀ y ∈ ws, ∃ seg, y = '/' :: seg ∧ IsNameSeg seg := by
  rw [matches_rule (n := "NAME") rfl]
  unfold_rule
  rw [matches_seq]; simp only [SeqM]
  constructor
  · rintro ⟨w1, w2, rfl, h1, w3, w4, rfl, h3, w5, w6, rfl, h5, rfl⟩
    obtain ⟨ws, rfl, hall⟩ := matches_star.mp h5
    rw [rule_SLASH] at h1; subst h1
    exact ⟨w3, ws, by simp, (rule_NAME_SEGMENT _).mp h3, fun y hy => (slash_seg y).mp (hall y hy)⟩
  · rintro ⟨s, ws, rfl, hs, hall⟩
    exact ⟨['/'], s ++ ws.flatten, rfl, (rule_SLASH _).mpr rfl, s, ws.flatten, rfl,
      (rule_NAME_SEGMENT _).mpr hs, ws.flatten, [], by simp,
      matches_star.mpr ⟨ws, rfl, fun y hy => (slash_seg y).mpr (hall y hy)⟩, rfl⟩

theorem name_pieces : ∀ ws : List (List Char), (∀ y ∈ ws, ∃ seg, y = '/' :: seg ∧ IsNameSeg seg) →
    ∀ s, IsNameSeg s → NameGram ('/' :: (s ++ ws.flatten))
  | [], _, s, hs => by simpa using NameGram.one s hs
  | y :: ys, hall, s, hs => by
    obtain ⟨seg, rfl, hseg⟩ := hall y (by simp)
    have ih := name_pieces ys (fun z hz => hall z (by simp [hz])) seg hseg
    have := NameGram.cons s ('/' :: (seg ++ ys.flatten)) hs ih
    simpa [List.append_assoc] using this

theorem nameGram_form {w : List Char} (h : NameGram w) :
    ∃ s ws : _, w = '/' :: (s ++ (ws : List (List Char)).flatten) ∧ IsNameSeg s ∧
      ∀ y ∈ ws, ∃ seg, y = '/' :: seg ∧ IsNameSeg seg := by
  induction h with
  | one s hs => exact ⟨s, [], by simp, hs, by simp⟩
  | cons s r hs _ ih =>
    obtain ⟨s', ws', rfl, hs', hall⟩ := ih
    refine ⟨s, ('/' :: s') :: ws', by simp, hs, ?_⟩
    intro y hy
    simp at hy
    rcases hy with rfl | hy
    · exact ⟨s', rfl, hs'⟩
    · exact hall y hy

/-- `NAME` は、`NameGram` に合う include 名。 -/
theorem rule_NAME (w : List Char) : Matches (.ref "NAME") w ↔ NameGram w := by
  rw [rule_NAME_form]
  constructor
  · rintro ⟨s, ws, rfl, hs, hall⟩
    exact name_pieces ws hall s hs
  · intro h
    exact nameGram_form h

/-! ### include の引数 -/

theorem wsplus_expr (w : List Char) : Matches (.plus (.ref "WS")) w ↔ IsWsPlus w := by
  rw [matches_plus]
  constructor
  · rintro ⟨y, ys, rfl, h1, hall⟩
    obtain ⟨hne, hy⟩ := (rule_WS _).mp h1
    refine ⟨by simp [hne], ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hy c hc
    · simp only [List.mem_flatten] at hc
      obtain ⟨z, hz, hcz⟩ := hc
      exact ((rule_WS z).mp (hall z hz)).2 c hcz
  · intro h
    exact ⟨w, [], by simp, (rule_WS _).mpr h, by simp⟩

/-- `INCLUDE_ARG` は、`ArgGram` に合う引数。 -/
theorem rule_INCLUDE_ARG (w : List Char) : Matches (.ref "INCLUDE_ARG") w ↔ ∃ kv, ArgGram w kv := by
  rw [matches_rule (n := "INCLUDE_ARG") rfl]
  unfold_rule
  rw [matches_seq]; simp only [SeqM]
  constructor
  · rintro ⟨w1, w2, rfl, h1, w3, w4, rfl, h3, w5, w6, rfl, h5, w7, w8, rfl, h7, w9, w10, rfl, h9, rfl⟩
    rw [rule_EQUAL] at h5; subst h5
    obtain ⟨p, hp⟩ := (rule_PATH _).mp h9
    have := ArgGram.mk w1 w3 w7 w9 p ((rule_IDENT _).mp h1) ((rule_WS_opt _).mp h3)
      ((rule_WS_opt _).mp h7) hp
    exact ⟨_, by simpa [List.append_assoc] using this⟩
  · rintro ⟨kv, h⟩
    cases h with
    | mk k w1 w2 pc p hk h1 h2 hp =>
      exact ⟨k, w1 ++ '=' :: (w2 ++ pc), by simp, (rule_IDENT _).mpr hk, w1, '=' :: (w2 ++ pc), rfl,
        (rule_WS_opt _).mpr h1, ['='], w2 ++ pc, rfl, (rule_EQUAL _).mpr rfl, w2, pc, rfl,
        (rule_WS_opt _).mpr h2, pc, [], by simp, (rule_PATH _).mpr ⟨p, hp⟩, rfl⟩

theorem arg_piece (y : List Char) :
    Matches (.seq [.plus (.ref "WS"), .ref "INCLUDE_ARG"]) y ↔
      ∃ a b, y = a ++ b ∧ IsWsPlus a ∧ ∃ kv, ArgGram b kv := by
  rw [matches_seq]; simp only [SeqM]
  constructor
  · rintro ⟨a, b, rfl, ha, c, d, rfl, hc, rfl⟩
    exact ⟨a, c, by simp, (wsplus_expr _).mp ha, (rule_INCLUDE_ARG _).mp hc⟩
  · rintro ⟨a, b, rfl, ha, hb⟩
    exact ⟨a, b, rfl, (wsplus_expr _).mpr ha, b, [], by simp, (rule_INCLUDE_ARG _).mpr hb, rfl⟩

theorem args_pieces : ∀ ys : List (List Char),
    (∀ z ∈ ys, ∃ a b, z = a ++ b ∧ IsWsPlus a ∧ ∃ kv, ArgGram b kv) →
    ∃ kvs, ArgsGram ys.flatten kvs ∧ kvs.length = ys.length
  | [], _ => ⟨[], ArgsGram.nil, rfl⟩
  | z :: zs, hall => by
    obtain ⟨a, b, rfl, ha, kv, hb⟩ := hall z (by simp)
    obtain ⟨kvs, hk, hl⟩ := args_pieces zs (fun u hu => hall u (by simp [hu]))
    exact ⟨kv :: kvs, by simpa using ArgsGram.cons a b _ kv kvs ha hb hk, by simp [hl]⟩

theorem argsGram_pieces {w : List Char} {kvs : List (String × Path)} (h : ArgsGram w kvs) :
    ∃ ys : List (List Char), w = ys.flatten ∧ ys.length = kvs.length ∧
      ∀ z ∈ ys, ∃ a b, z = a ++ b ∧ IsWsPlus a ∧ ∃ kv, ArgGram b kv := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons a b r kv kvs ha hb _ ih =>
    obtain ⟨ys, rfl, hl, hall⟩ := ih
    refine ⟨(a ++ b) :: ys, by simp, by simp [hl], ?_⟩
    intro z hz
    simp at hz
    rcases hz with rfl | hz
    · exact ⟨a, b, rfl, ha, kv, hb⟩
    · exact hall z hz

/-- `INCLUDE_ARGS?` は、`ArgsGram` に合う（引数なしを含む）。 -/
theorem rule_INCLUDE_ARGS_opt (w : List Char) :
    Matches (.opt (.ref "INCLUDE_ARGS")) w ↔ ∃ kvs, ArgsGram w kvs := by
  rw [matches_opt, matches_rule (n := "INCLUDE_ARGS") rfl]
  unfold_rule
  rw [matches_plus]
  constructor
  · rintro (rfl | ⟨y, ys, rfl, h1, hall⟩)
    · exact ⟨_, ArgsGram.nil⟩
    · obtain ⟨a, b, rfl, ha, kv, hb⟩ := (arg_piece y).mp h1
      obtain ⟨kvs, hk, _⟩ := args_pieces ys (fun z hz => (arg_piece z).mp (hall z hz))
      exact ⟨kv :: kvs, by simpa [List.append_assoc] using ArgsGram.cons a b _ kv kvs ha hb hk⟩
  · rintro ⟨kvs, h⟩
    cases h with
    | nil => exact Or.inl rfl
    | cons a b r kv kvs ha hb hr =>
      obtain ⟨ys, rfl, _, hall⟩ := argsGram_pieces hr
      refine Or.inr ⟨a ++ b, ys, by simp [List.append_assoc], (arg_piece _).mpr ⟨a, b, rfl, ha, kv, hb⟩, ?_⟩
      intro z hz
      exact (arg_piece z).mpr (hall z hz)

/-! ### タグの開閉 -/

theorem seqM_append {es fs : List Ex} {w : List Char} :
    SeqM (es ++ fs) w ↔ ∃ w1 w2, w = w1 ++ w2 ∧ SeqM es w1 ∧ SeqM fs w2 := by
  induction es generalizing w with
  | nil =>
    simp only [List.nil_append, SeqM]
    constructor
    · intro h; exact ⟨[], w, by simp, rfl, h⟩
    · rintro ⟨w1, w2, rfl, rfl, h⟩; simpa using h
  | cons e es ih =>
    simp only [List.cons_append, SeqM, ih]
    constructor
    · rintro ⟨a, b, rfl, ha, b1, b2, rfl, hb1, hb2⟩
      exact ⟨a ++ b1, b2, by simp, ⟨a, b1, rfl, ha, hb1⟩, hb2⟩
    · rintro ⟨w1, w2, rfl, ⟨a, b, rfl, ha, hb⟩, hw2⟩
      exact ⟨a, b ++ w2, by simp, ha, b, w2, rfl, hb, hw2⟩

theorem rule_OPEN (w : List Char) : Matches (.ref "OPEN") w ↔ w = ['{', '['] :=
  (rule_lit (n := "OPEN") (s := "{[") rfl).trans Iff.rfl
theorem rule_CLOSE (w : List Char) : Matches (.ref "CLOSE") w ↔ w = [']', '}'] :=
  (rule_lit (n := "CLOSE") (s := "]}") rfl).trans Iff.rfl
theorem rule_DASH (w : List Char) : Matches (.ref "DASH") w ↔ w = ['-'] :=
  (rule_lit (n := "DASH") (s := "-") rfl).trans Iff.rfl

theorem opt_dash (w : List Char) : Matches (.opt (.ref "DASH")) w ↔ ∃ l : Bool, w = (if l then ['-'] else []) := by
  rw [matches_opt, rule_DASH]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false, by simp⟩
    · exact ⟨true, by simp⟩
  · rintro ⟨l, rfl⟩
    cases l
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)

theorem rule_TAG_OPEN (w : List Char) :
    Matches (.ref "TAG_OPEN") w ↔ ∃ l : Bool, w = '{' :: '[' :: (if l then ['-'] else []) := by
  rw [matches_rule (n := "TAG_OPEN") rfl]
  unfold_rule
  rw [matches_seq]; simp only [SeqM]
  constructor
  · rintro ⟨a, b, rfl, ha, c, d, rfl, hc, rfl⟩
    rw [rule_OPEN] at ha; subst ha
    obtain ⟨l, rfl⟩ := (opt_dash _).mp hc
    exact ⟨l, by simp⟩
  · rintro ⟨l, rfl⟩
    exact ⟨['{', '['], (if l then ['-'] else []), rfl, (rule_OPEN _).mpr rfl,
      (if l then ['-'] else []), [], by simp, (opt_dash _).mpr ⟨l, rfl⟩, rfl⟩

theorem rule_TAG_CLOSE (w : List Char) :
    Matches (.ref "TAG_CLOSE") w ↔ ∃ r : Bool, w = (if r then ['-'] else []) ++ [']', '}'] := by
  rw [matches_rule (n := "TAG_CLOSE") rfl]
  unfold_rule
  rw [matches_seq]; simp only [SeqM]
  constructor
  · rintro ⟨a, b, rfl, ha, c, d, rfl, hc, rfl⟩
    obtain ⟨r, rfl⟩ := (opt_dash _).mp ha
    rw [rule_CLOSE] at hc; subst hc
    exact ⟨r, by simp⟩
  · rintro ⟨r, rfl⟩
    exact ⟨(if r then ['-'] else []), [']', '}'], rfl, (opt_dash _).mpr ⟨r, rfl⟩, [']', '}'], [], by simp,
      (rule_CLOSE _).mpr rfl, rfl⟩

/-- `TAG_OPEN ... TAG_CLOSE` で挟んだ規則：トークン `tag l r m` を文字列に戻したもの（`unlexTok`）になる。 -/
theorem matches_tag (mid : List Ex) (w : List Char) :
    Matches (.seq (.ref "TAG_OPEN" :: (mid ++ [.ref "TAG_CLOSE"]))) w ↔
      ∃ (l r : Bool) (m : List Char), w = unlexTok (.tag l r m) ∧ SeqM mid m := by
  rw [matches_seq]
  simp only [SeqM, seqM_append]
  constructor
  · rintro ⟨a, b, rfl, ha, m, c, rfl, hm, c1, c2, rfl, hc1, rfl⟩
    obtain ⟨l, rfl⟩ := (rule_TAG_OPEN _).mp ha
    obtain ⟨r, rfl⟩ := (rule_TAG_CLOSE _).mp hc1
    exact ⟨l, r, m, by simp [unlexTok, tagBody], hm⟩
  · rintro ⟨l, r, m, rfl, hm⟩
    refine ⟨'{' :: '[' :: (if l then ['-'] else []),
      m ++ ((if r then ['-'] else []) ++ [']', '}']), by simp [unlexTok, tagBody],
      (rule_TAG_OPEN _).mpr ⟨l, rfl⟩, m, (if r then ['-'] else []) ++ [']', '}'], rfl, hm,
      (if r then ['-'] else []) ++ [']', '}'], [], by simp, (rule_TAG_CLOSE _).mpr ⟨r, rfl⟩, rfl⟩

/-! ### タグの中身 -/

theorem rule_EXPR (w : List Char) : Matches (.ref "EXPR") w ↔ ∃ p, PathGram w p := by
  rw [matches_rule (n := "EXPR") rfl]
  unfold_rule
  exact rule_PATH w

theorem rule_HASH (w : List Char) : Matches (.ref "HASH") w ↔ w = ['#'] :=
  (rule_lit (n := "HASH") (s := "#") rfl).trans Iff.rfl

/-- `# WS? KW WS+ EXPR WS?`：`if`、`unless` の開き。 -/
theorem mid_open_path {kwRule kw : String} (hkw : ∀ w, Matches (.ref kwRule) w ↔ w = kw.toList)
    (m : List Char) :
    SeqM [.ref "HASH", .opt (.ref "WS"), .ref kwRule, .plus (.ref "WS"), .ref "EXPR", .opt (.ref "WS")] m ↔
      ∃ (w1 w2 pc w3 : List Char) (p : Path), m = '#' :: w1 ++ kw.toList ++ w2 ++ pc ++ w3 ∧ IsWsOpt w1 ∧
        IsWsPlus w2 ∧ PathGram pc p ∧ IsWsOpt w3 := by
  simp only [SeqM]
  constructor
  · rintro ⟨a0, r0, rfl, h0, a1, r1, rfl, h1, a2, r2, rfl, h2, a3, r3, rfl, h3, a4, r4, rfl, h4,
      a5, r5, rfl, h5, rfl⟩
    have e0 := (rule_HASH _).mp h0; subst e0
    have e2 := (hkw _).mp h2; subst e2
    obtain ⟨p, hp⟩ := (rule_EXPR _).mp h4
    exact ⟨a1, a3, a4, a5, p, by simp [List.append_assoc], (rule_WS_opt _).mp h1,
      (wsplus_expr _).mp h3, hp, (rule_WS_opt _).mp h5⟩
  · rintro ⟨w1, w2, pc, w3, p, rfl, h1, h2, h3, h4⟩
    exact ⟨['#'], w1 ++ (kw.toList ++ (w2 ++ (pc ++ (w3 ++ [])))), by simp [List.append_assoc],
      (rule_HASH _).mpr rfl, w1, kw.toList ++ (w2 ++ (pc ++ (w3 ++ []))), rfl, (rule_WS_opt _).mpr h1,
      kw.toList, w2 ++ (pc ++ (w3 ++ [])), rfl, (hkw _).mpr rfl, w2, pc ++ (w3 ++ []), rfl,
      (wsplus_expr _).mpr h2, pc, w3 ++ [], rfl, (rule_EXPR _).mpr ⟨p, h3⟩, w3, [], rfl,
      (rule_WS_opt _).mpr h4, rfl⟩

theorem rule_SLASH' (w : List Char) : Matches (.ref "SLASH") w ↔ w = ['/'] := rule_SLASH w

/-- `lead WS? KW WS?`：`else` と、閉じタグ。 -/
theorem mid_bare {leadRule kwRule kw : String} {lc : Char}
    (hlead : ∀ w, Matches (.ref leadRule) w ↔ w = [lc])
    (hkw : ∀ w, Matches (.ref kwRule) w ↔ w = kw.toList) (m : List Char) :
    SeqM [.ref leadRule, .opt (.ref "WS"), .ref kwRule, .opt (.ref "WS")] m ↔
      ∃ w1 w2 : List Char, m = lc :: w1 ++ kw.toList ++ w2 ∧ IsWsOpt w1 ∧ IsWsOpt w2 := by
  simp only [SeqM]
  constructor
  · rintro ⟨a0, r0, rfl, h0, a1, r1, rfl, h1, a2, r2, rfl, h2, a3, r3, rfl, h3, rfl⟩
    have e0 := (hlead _).mp h0; subst e0
    have e2 := (hkw _).mp h2; subst e2
    exact ⟨a1, a3, by simp [List.append_assoc], (rule_WS_opt _).mp h1, (rule_WS_opt _).mp h3⟩
  · rintro ⟨w1, w2, rfl, h1, h2⟩
    exact ⟨[lc], w1 ++ (kw.toList ++ (w2 ++ [])), by simp [List.append_assoc], (hlead _).mpr rfl,
      w1, kw.toList ++ (w2 ++ []), rfl, (rule_WS_opt _).mpr h1,
      kw.toList, w2 ++ [], rfl, (hkw _).mpr rfl, w2, [], rfl, (rule_WS_opt _).mpr h2, rfl⟩

theorem rule_KW_IF (w : List Char) : Matches (.ref "KW_IF") w ↔ w = "if".toList :=
  rule_lit (n := "KW_IF") (s := "if") rfl
theorem rule_KW_UNLESS (w : List Char) : Matches (.ref "KW_UNLESS") w ↔ w = "unless".toList :=
  rule_lit (n := "KW_UNLESS") (s := "unless") rfl
theorem rule_KW_ELSE (w : List Char) : Matches (.ref "KW_ELSE") w ↔ w = "else".toList :=
  rule_lit (n := "KW_ELSE") (s := "else") rfl
theorem rule_KW_EACH (w : List Char) : Matches (.ref "KW_EACH") w ↔ w = "each".toList :=
  rule_lit (n := "KW_EACH") (s := "each") rfl
theorem rule_KW_AS (w : List Char) : Matches (.ref "KW_AS") w ↔ w = "as".toList :=
  rule_lit (n := "KW_AS") (s := "as") rfl
theorem rule_KW_UNSECURE (w : List Char) : Matches (.ref "KW_UNSECURE") w ↔ w = "unsecure".toList :=
  rule_lit (n := "KW_UNSECURE") (s := "unsecure") rfl
theorem rule_KW_INCLUDE (w : List Char) : Matches (.ref "KW_INCLUDE") w ↔ w = "include".toList :=
  rule_lit (n := "KW_INCLUDE") (s := "include") rfl

/-- `each` の開き：`# WS? each WS+ EXPR WS+ as WS+ IDENT WS?`。 -/
theorem mid_each (m : List Char) :
    SeqM [.ref "HASH", .opt (.ref "WS"), .ref "KW_EACH", .plus (.ref "WS"), .ref "EXPR",
      .plus (.ref "WS"), .ref "KW_AS", .plus (.ref "WS"), .ref "IDENT", .opt (.ref "WS")] m ↔
      ∃ (w1 w2 pc w3 w4 ic w5 : List Char) (p : Path),
        m = '#' :: w1 ++ "each".toList ++ w2 ++ pc ++ w3 ++ "as".toList ++ w4 ++ ic ++ w5 ∧
        IsWsOpt w1 ∧ IsWsPlus w2 ∧ PathGram pc p ∧ IsWsPlus w3 ∧ IsWsPlus w4 ∧ IsIdent ic ∧ IsWsOpt w5 := by
  simp only [SeqM]
  constructor
  · rintro ⟨a0, r0, rfl, h0, a1, r1, rfl, h1, a2, r2, rfl, h2, a3, r3, rfl, h3, a4, r4, rfl, h4,
      a5, r5, rfl, h5, a6, r6, rfl, h6, a7, r7, rfl, h7, a8, r8, rfl, h8, a9, r9, rfl, h9, rfl⟩
    have e0 := (rule_HASH _).mp h0; subst e0
    have e2 := (rule_KW_EACH _).mp h2; subst e2
    have e6 := (rule_KW_AS _).mp h6; subst e6
    obtain ⟨p, hp⟩ := (rule_EXPR _).mp h4
    exact ⟨a1, a3, a4, a5, a7, a8, a9, p, by simp [List.append_assoc], (rule_WS_opt _).mp h1,
      (wsplus_expr _).mp h3, hp, (wsplus_expr _).mp h5, (wsplus_expr _).mp h7, (rule_IDENT _).mp h8,
      (rule_WS_opt _).mp h9⟩
  · rintro ⟨w1, w2, pc, w3, w4, ic, w5, p, rfl, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨['#'], w1 ++ ("each".toList ++ (w2 ++ (pc ++ (w3 ++ ("as".toList ++ (w4 ++ (ic ++ (w5 ++ [])))))))),
      by simp [List.append_assoc], (rule_HASH _).mpr rfl,
      w1, "each".toList ++ (w2 ++ (pc ++ (w3 ++ ("as".toList ++ (w4 ++ (ic ++ (w5 ++ []))))))), rfl,
      (rule_WS_opt _).mpr h1,
      "each".toList, w2 ++ (pc ++ (w3 ++ ("as".toList ++ (w4 ++ (ic ++ (w5 ++ [])))))), rfl,
      (rule_KW_EACH _).mpr rfl,
      w2, pc ++ (w3 ++ ("as".toList ++ (w4 ++ (ic ++ (w5 ++ []))))), rfl, (wsplus_expr _).mpr h2,
      pc, w3 ++ ("as".toList ++ (w4 ++ (ic ++ (w5 ++ [])))), rfl, (rule_EXPR _).mpr ⟨p, h3⟩,
      w3, "as".toList ++ (w4 ++ (ic ++ (w5 ++ []))), rfl, (wsplus_expr _).mpr h4,
      "as".toList, w4 ++ (ic ++ (w5 ++ [])), rfl, (rule_KW_AS _).mpr rfl,
      w4, ic ++ (w5 ++ []), rfl, (wsplus_expr _).mpr h5,
      ic, w5 ++ [], rfl, (rule_IDENT _).mpr h6,
      w5, [], rfl, (rule_WS_opt _).mpr h7, rfl⟩

theorem rule_VAR (m : List Char) :
    Matches (.ref "VAR") m ↔
      ∃ (w1 pc mc w2 : List Char) (p : Path) (mo : Modifier), m = w1 ++ pc ++ mc ++ w2 ∧
        IsWsOpt w1 ∧ PathGram pc p ∧ ModGram mc mo ∧ IsWsOpt w2 := by
  rw [matches_rule (n := "VAR") rfl]
  unfold_rule
  rw [matches_seq]; simp only [SeqM]
  constructor
  · rintro ⟨a0, r0, rfl, h0, a1, r1, rfl, h1, a2, r2, rfl, h2, a3, r3, rfl, h3, rfl⟩
    obtain ⟨p, hp⟩ := (rule_PATH _).mp h1
    obtain ⟨mo, hmo⟩ := (rule_MODIFIER_opt _).mp h2
    exact ⟨a0, a1, a2, a3, p, mo, by simp [List.append_assoc], (rule_WS_opt _).mp h0, hp, hmo,
      (rule_WS_opt _).mp h3⟩
  · rintro ⟨w1, pc, mc, w2, p, mo, rfl, h1, h2, h3, h4⟩
    exact ⟨w1, pc ++ (mc ++ (w2 ++ [])), by simp [List.append_assoc], (rule_WS_opt _).mpr h1,
      pc, mc ++ (w2 ++ []), rfl, (rule_PATH _).mpr ⟨p, h2⟩,
      mc, w2 ++ [], rfl, (rule_MODIFIER_opt _).mpr ⟨mo, h3⟩, w2, [], rfl, (rule_WS_opt _).mpr h4, rfl⟩

theorem rule_UNSECURE_EXPR (m : List Char) :
    Matches (.ref "UNSECURE_EXPR") m ↔
      ∃ (w1 pc w2 : List Char) (p : Path), m = '!' :: "unsecure".toList ++ w1 ++ pc ++ w2 ∧
        IsWsPlus w1 ∧ PathGram pc p ∧ IsWsOpt w2 := by
  rw [matches_rule (n := "UNSECURE_EXPR") rfl]
  unfold_rule
  rw [matches_seq]; simp only [SeqM]
  constructor
  · rintro ⟨a0, r0, rfl, h0, a1, r1, rfl, h1, a2, r2, rfl, h2, a3, r3, rfl, h3, a4, r4, rfl, h4, rfl⟩
    have e0 := (rule_EXCLAIM _).mp h0; subst e0
    have e1 := (rule_KW_UNSECURE _).mp h1; subst e1
    obtain ⟨p, hp⟩ := (rule_PATH _).mp h3
    exact ⟨a2, a3, a4, p, by simp [List.append_assoc], (wsplus_expr _).mp h2, hp, (rule_WS_opt _).mp h4⟩
  · rintro ⟨w1, pc, w2, p, rfl, h1, h2, h3⟩
    exact ⟨['!'], "unsecure".toList ++ (w1 ++ (pc ++ (w2 ++ []))), by simp [List.append_assoc],
      (rule_EXCLAIM _).mpr rfl, "unsecure".toList, w1 ++ (pc ++ (w2 ++ [])), rfl,
      (rule_KW_UNSECURE _).mpr rfl, w1, pc ++ (w2 ++ []), rfl, (wsplus_expr _).mpr h1,
      pc, w2 ++ [], rfl, (rule_PATH _).mpr ⟨p, h2⟩, w2, [], rfl, (rule_WS_opt _).mpr h3, rfl⟩

/-- `INCLUDE`：引数名の重複の禁止（文法の外）を除いた形。 -/
theorem rule_INCLUDE (m : List Char) :
    Matches (.ref "INCLUDE") m ↔
      ∃ (w1 nc ac w2 : List Char) (kvs : List (String × Path)),
        m = '!' :: "include".toList ++ w1 ++ nc ++ ac ++ w2 ∧
        IsWsPlus w1 ∧ NameGram nc ∧ ArgsGram ac kvs ∧ IsWsOpt w2 := by
  rw [matches_rule (n := "INCLUDE") rfl]
  unfold_rule
  rw [matches_seq]; simp only [SeqM]
  constructor
  · rintro ⟨a0, r0, rfl, h0, a1, r1, rfl, h1, a2, r2, rfl, h2, a3, r3, rfl, h3, a4, r4, rfl, h4,
      a5, r5, rfl, h5, rfl⟩
    have e0 := (rule_EXCLAIM _).mp h0; subst e0
    have e1 := (rule_KW_INCLUDE _).mp h1; subst e1
    obtain ⟨kvs, hk⟩ := (rule_INCLUDE_ARGS_opt _).mp h4
    exact ⟨a2, a3, a4, a5, kvs, by simp [List.append_assoc], (wsplus_expr _).mp h2,
      (rule_NAME _).mp h3, hk, (rule_WS_opt _).mp h5⟩
  · rintro ⟨w1, nc, ac, w2, kvs, rfl, h1, h2, h3, h4⟩
    exact ⟨['!'], "include".toList ++ (w1 ++ (nc ++ (ac ++ (w2 ++ [])))), by simp [List.append_assoc],
      (rule_EXCLAIM _).mpr rfl, "include".toList, w1 ++ (nc ++ (ac ++ (w2 ++ []))), rfl,
      (rule_KW_INCLUDE _).mpr rfl, w1, nc ++ (ac ++ (w2 ++ [])), rfl, (wsplus_expr _).mpr h1,
      nc, ac ++ (w2 ++ []), rfl, (rule_NAME _).mpr h2, ac, w2 ++ [], rfl,
      (rule_INCLUDE_ARGS_opt _).mpr ⟨kvs, h3⟩, w2, [], rfl, (rule_WS_opt _).mpr h4, rfl⟩

/-! ### タグ 1 つの規則と `TagGram` -/

theorem seqM_single {e : Ex} {m : List Char} : SeqM [e] m ↔ Matches e m := by
  simp only [SeqM]
  constructor
  · rintro ⟨a, b, rfl, h, rfl⟩; simpa using h
  · intro h; exact ⟨m, [], by simp, h, rfl⟩

theorem node_VAR (w : List Char) :
    Matches (.ref "VAR_NODE") w ↔
      ∃ (l r : Bool) (m : List Char) (p : Path) (mo : Modifier),
        w = unlexTok (.tag l r m) ∧ TagGram m (.var p mo) := by
  rw [matches_rule (n := "VAR_NODE") rfl]
  unfold_rule
  show Matches (.seq (.ref "TAG_OPEN" :: ([.ref "VAR"] ++ [.ref "TAG_CLOSE"]))) w ↔ _
  rw [matches_tag]
  constructor
  · rintro ⟨l, r, m, rfl, hm⟩
    obtain ⟨w1, pc, mc, w2, p, mo, rfl, h1, h2, h3, h4⟩ := (rule_VAR _).mp (seqM_single.mp hm)
    exact ⟨l, r, _, p, mo, rfl, TagGram.var w1 pc mc w2 p mo h1 h2 h3 h4⟩
  · rintro ⟨l, r, m, p, mo, rfl, h⟩
    cases h with
    | var w1 pc mc w2 p mo h1 h2 h3 h4 =>
      exact ⟨l, r, _, rfl, seqM_single.mpr ((rule_VAR _).mpr ⟨w1, pc, mc, w2, p, mo, rfl, h1, h2, h3, h4⟩)⟩

theorem node_UNSECURE (w : List Char) :
    Matches (.ref "UNSECURE_OUTPUT") w ↔
      ∃ (l r : Bool) (m : List Char) (p : Path),
        w = unlexTok (.tag l r m) ∧ TagGram m (.unsecure p) := by
  rw [matches_rule (n := "UNSECURE_OUTPUT") rfl]
  unfold_rule
  show Matches (.seq (.ref "TAG_OPEN" :: ([.ref "UNSECURE_EXPR"] ++ [.ref "TAG_CLOSE"]))) w ↔ _
  rw [matches_tag]
  constructor
  · rintro ⟨l, r, m, rfl, hm⟩
    obtain ⟨w1, pc, w2, p, rfl, h1, h2, h3⟩ := (rule_UNSECURE_EXPR _).mp (seqM_single.mp hm)
    exact ⟨l, r, _, p, rfl, TagGram.unsecure w1 pc w2 p h1 h2 h3⟩
  · rintro ⟨l, r, m, p, rfl, h⟩
    cases h with
    | unsecure w1 pc w2 p h1 h2 h3 =>
      exact ⟨l, r, _, rfl, seqM_single.mpr ((rule_UNSECURE_EXPR _).mpr ⟨w1, pc, w2, p, rfl, h1, h2, h3⟩)⟩

theorem node_IF_OPEN (w : List Char) :
    Matches (.ref "IF_OPEN") w ↔
      ∃ (l r : Bool) (m : List Char) (p : Path), w = unlexTok (.tag l r m) ∧ TagGram m (.ifOpen p) := by
  rw [matches_rule (n := "IF_OPEN") rfl]
  unfold_rule
  show Matches (.seq (.ref "TAG_OPEN" :: ([.ref "HASH", .opt (.ref "WS"), .ref "KW_IF", .plus (.ref "WS"),
    .ref "EXPR", .opt (.ref "WS")] ++ [.ref "TAG_CLOSE"]))) w ↔ _
  rw [matches_tag]
  constructor
  · rintro ⟨l, r, m, rfl, hm⟩
    obtain ⟨w1, w2, pc, w3, p, rfl, h1, h2, h3, h4⟩ := (mid_open_path rule_KW_IF m).mp hm
    exact ⟨l, r, _, p, rfl, TagGram.ifOpen w1 w2 pc w3 p h1 h2 h3 h4⟩
  · rintro ⟨l, r, m, p, rfl, h⟩
    cases h with
    | ifOpen w1 w2 pc w3 p h1 h2 h3 h4 =>
      exact ⟨l, r, _, rfl, (mid_open_path rule_KW_IF _).mpr ⟨w1, w2, pc, w3, p, rfl, h1, h2, h3, h4⟩⟩

theorem node_UNLESS_OPEN (w : List Char) :
    Matches (.ref "UNLESS_OPEN") w ↔
      ∃ (l r : Bool) (m : List Char) (p : Path), w = unlexTok (.tag l r m) ∧ TagGram m (.unlessOpen p) := by
  rw [matches_rule (n := "UNLESS_OPEN") rfl]
  unfold_rule
  show Matches (.seq (.ref "TAG_OPEN" :: ([.ref "HASH", .opt (.ref "WS"), .ref "KW_UNLESS", .plus (.ref "WS"),
    .ref "EXPR", .opt (.ref "WS")] ++ [.ref "TAG_CLOSE"]))) w ↔ _
  rw [matches_tag]
  constructor
  · rintro ⟨l, r, m, rfl, hm⟩
    obtain ⟨w1, w2, pc, w3, p, rfl, h1, h2, h3, h4⟩ := (mid_open_path rule_KW_UNLESS m).mp hm
    exact ⟨l, r, _, p, rfl, TagGram.unlessOpen w1 w2 pc w3 p h1 h2 h3 h4⟩
  · rintro ⟨l, r, m, p, rfl, h⟩
    cases h with
    | unlessOpen w1 w2 pc w3 p h1 h2 h3 h4 =>
      exact ⟨l, r, _, rfl, (mid_open_path rule_KW_UNLESS _).mpr ⟨w1, w2, pc, w3, p, rfl, h1, h2, h3, h4⟩⟩

theorem node_ELSE_OPEN (w : List Char) :
    Matches (.ref "ELSE_OPEN") w ↔
      ∃ (l r : Bool) (m : List Char), w = unlexTok (.tag l r m) ∧ TagGram m .elseTag := by
  rw [matches_rule (n := "ELSE_OPEN") rfl]
  unfold_rule
  show Matches (.seq (.ref "TAG_OPEN" :: ([.ref "HASH", .opt (.ref "WS"), .ref "KW_ELSE", .opt (.ref "WS")] ++
    [.ref "TAG_CLOSE"]))) w ↔ _
  rw [matches_tag]
  constructor
  · rintro ⟨l, r, m, rfl, hm⟩
    obtain ⟨w1, w2, rfl, h1, h2⟩ := (mid_bare rule_HASH rule_KW_ELSE m).mp hm
    exact ⟨l, r, _, rfl, TagGram.elseTag w1 w2 h1 h2⟩
  · rintro ⟨l, r, m, rfl, h⟩
    cases h with
    | elseTag w1 w2 h1 h2 =>
      exact ⟨l, r, _, rfl, (mid_bare rule_HASH rule_KW_ELSE _).mpr ⟨w1, w2, rfl, h1, h2⟩⟩

theorem node_IF_CLOSE (w : List Char) :
    Matches (.ref "IF_CLOSE") w ↔
      ∃ (l r : Bool) (m : List Char), w = unlexTok (.tag l r m) ∧ TagGram m .ifClose := by
  rw [matches_rule (n := "IF_CLOSE") rfl]
  unfold_rule
  show Matches (.seq (.ref "TAG_OPEN" :: ([.ref "SLASH", .opt (.ref "WS"), .ref "KW_IF", .opt (.ref "WS")] ++
    [.ref "TAG_CLOSE"]))) w ↔ _
  rw [matches_tag]
  constructor
  · rintro ⟨l, r, m, rfl, hm⟩
    obtain ⟨w1, w2, rfl, h1, h2⟩ := (mid_bare rule_SLASH rule_KW_IF m).mp hm
    exact ⟨l, r, _, rfl, TagGram.ifClose w1 w2 h1 h2⟩
  · rintro ⟨l, r, m, rfl, h⟩
    cases h with
    | ifClose w1 w2 h1 h2 =>
      exact ⟨l, r, _, rfl, (mid_bare rule_SLASH rule_KW_IF _).mpr ⟨w1, w2, rfl, h1, h2⟩⟩

theorem node_UNLESS_CLOSE (w : List Char) :
    Matches (.ref "UNLESS_CLOSE") w ↔
      ∃ (l r : Bool) (m : List Char), w = unlexTok (.tag l r m) ∧ TagGram m .unlessClose := by
  rw [matches_rule (n := "UNLESS_CLOSE") rfl]
  unfold_rule
  show Matches (.seq (.ref "TAG_OPEN" :: ([.ref "SLASH", .opt (.ref "WS"), .ref "KW_UNLESS", .opt (.ref "WS")] ++
    [.ref "TAG_CLOSE"]))) w ↔ _
  rw [matches_tag]
  constructor
  · rintro ⟨l, r, m, rfl, hm⟩
    obtain ⟨w1, w2, rfl, h1, h2⟩ := (mid_bare rule_SLASH rule_KW_UNLESS m).mp hm
    exact ⟨l, r, _, rfl, TagGram.unlessClose w1 w2 h1 h2⟩
  · rintro ⟨l, r, m, rfl, h⟩
    cases h with
    | unlessClose w1 w2 h1 h2 =>
      exact ⟨l, r, _, rfl, (mid_bare rule_SLASH rule_KW_UNLESS _).mpr ⟨w1, w2, rfl, h1, h2⟩⟩

theorem node_EACH_CLOSE (w : List Char) :
    Matches (.ref "EACH_CLOSE") w ↔
      ∃ (l r : Bool) (m : List Char), w = unlexTok (.tag l r m) ∧ TagGram m .eachClose := by
  rw [matches_rule (n := "EACH_CLOSE") rfl]
  unfold_rule
  show Matches (.seq (.ref "TAG_OPEN" :: ([.ref "SLASH", .opt (.ref "WS"), .ref "KW_EACH", .opt (.ref "WS")] ++
    [.ref "TAG_CLOSE"]))) w ↔ _
  rw [matches_tag]
  constructor
  · rintro ⟨l, r, m, rfl, hm⟩
    obtain ⟨w1, w2, rfl, h1, h2⟩ := (mid_bare rule_SLASH rule_KW_EACH m).mp hm
    exact ⟨l, r, _, rfl, TagGram.eachClose w1 w2 h1 h2⟩
  · rintro ⟨l, r, m, rfl, h⟩
    cases h with
    | eachClose w1 w2 h1 h2 =>
      exact ⟨l, r, _, rfl, (mid_bare rule_SLASH rule_KW_EACH _).mpr ⟨w1, w2, rfl, h1, h2⟩⟩

theorem node_EACH_OPEN (w : List Char) :
    Matches (.ref "EACH_OPEN") w ↔
      ∃ (l r : Bool) (m : List Char) (p : Path) (name : String),
        w = unlexTok (.tag l r m) ∧ TagGram m (.eachOpen p name) := by
  rw [matches_rule (n := "EACH_OPEN") rfl]
  unfold_rule
  show Matches (.seq (.ref "TAG_OPEN" :: ([.ref "HASH", .opt (.ref "WS"), .ref "KW_EACH", .plus (.ref "WS"),
    .ref "EXPR", .plus (.ref "WS"), .ref "KW_AS", .plus (.ref "WS"), .ref "IDENT", .opt (.ref "WS")] ++
    [.ref "TAG_CLOSE"]))) w ↔ _
  rw [matches_tag]
  constructor
  · rintro ⟨l, r, m, rfl, hm⟩
    obtain ⟨w1, w2, pc, w3, w4, ic, w5, p, rfl, h1, h2, h3, h4, h5, h6, h7⟩ := (mid_each m).mp hm
    exact ⟨l, r, _, p, String.ofList ic, rfl, TagGram.eachOpen w1 w2 pc w3 w4 ic w5 p h1 h2 h3 h4 h5 h6 h7⟩
  · rintro ⟨l, r, m, p, name, rfl, h⟩
    cases h with
    | eachOpen w1 w2 pc w3 w4 ic w5 p h1 h2 h3 h4 h5 h6 h7 =>
      exact ⟨l, r, _, rfl, (mid_each _).mpr ⟨w1, w2, pc, w3, w4, ic, w5, p, rfl, h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- `include` のタグの内側（引数名の重複の禁止を除く）。 -/
def IncludeShape (m : List Char) (name : String) (args : List (String × Path)) : Prop :=
  ∃ (w1 nc ac w2 : List Char), m = '!' :: "include".toList ++ w1 ++ nc ++ ac ++ w2 ∧
    IsWsPlus w1 ∧ NameGram nc ∧ ArgsGram ac args ∧ IsWsOpt w2 ∧ name = String.ofList nc

/-- `TagGram` の `include` は、形（`IncludeShape`）と、引数名の重複の禁止（追加制約の (3)）に分かれる。 -/
theorem tagGram_include_iff (m : List Char) (name : String) (args : List (String × Path)) :
    TagGram m (.include name args) ↔ IncludeShape m name args ∧ (args.map Prod.fst).Nodup := by
  constructor
  · intro h
    cases h with
    | «include» w1 nc ac w2 args h1 h2 h3 h4 h5 =>
      exact ⟨⟨w1, nc, ac, w2, rfl, h1, h2, h3, h5, rfl⟩, h4⟩
  · rintro ⟨⟨w1, nc, ac, w2, rfl, h1, h2, h3, h5, rfl⟩, h4⟩
    exact TagGram.include w1 nc ac w2 args h1 h2 h3 h4 h5

theorem node_INCLUDE (w : List Char) :
    Matches (.ref "INCLUDE_NODE") w ↔
      ∃ (l r : Bool) (m : List Char) (name : String) (args : List (String × Path)),
        w = unlexTok (.tag l r m) ∧ IncludeShape m name args := by
  rw [matches_rule (n := "INCLUDE_NODE") rfl]
  unfold_rule
  show Matches (.seq (.ref "TAG_OPEN" :: ([.ref "INCLUDE"] ++ [.ref "TAG_CLOSE"]))) w ↔ _
  rw [matches_tag]
  constructor
  · rintro ⟨l, r, m, rfl, hm⟩
    obtain ⟨w1, nc, ac, w2, kvs, rfl, h1, h2, h3, h4⟩ := (rule_INCLUDE _).mp (seqM_single.mp hm)
    exact ⟨l, r, _, String.ofList nc, kvs, rfl, w1, nc, ac, w2, rfl, h1, h2, h3, h4, rfl⟩
  · rintro ⟨l, r, m, name, args, rfl, w1, nc, ac, w2, rfl, h1, h2, h3, h4, rfl⟩
    exact ⟨l, r, _, rfl, seqM_single.mpr ((rule_INCLUDE _).mpr ⟨w1, nc, ac, w2, args, rfl, h1, h2, h3, h4⟩)⟩

theorem rule_PERCENT (w : List Char) : Matches (.ref "PERCENT") w ↔ w = ['%'] :=
  (rule_lit (n := "PERCENT") (s := "%") rfl).trans Iff.rfl

/-- コメント：`%` に、`]}` を含まない内容が続く。 -/
theorem node_COMMENT (w : List Char) :
    Matches (.ref "COMMENT") w ↔
      ∃ (l r : Bool) (c : List Char), w = unlexTok (.tag l r ('%' :: c)) ∧
        ∀ p q, c ≠ p ++ "]}".toList ++ q := by
  rw [matches_rule (n := "COMMENT") rfl]
  unfold_rule
  show Matches (.seq (.ref "TAG_OPEN" :: ([.ref "PERCENT", .ref "COMMENT_CONTENT"] ++
    [.ref "TAG_CLOSE"]))) w ↔ _
  rw [matches_tag]
  simp only [SeqM]
  constructor
  · rintro ⟨l, r, m, rfl, a, b, rfl, ha, c, d, rfl, hc, rfl⟩
    rw [rule_PERCENT] at ha; subst ha
    rw [matches_rule (n := "COMMENT_CONTENT") rfl] at hc
    exact ⟨l, r, c, by simp, matches_not.mp hc⟩
  · rintro ⟨l, r, c, rfl, hc⟩
    refine ⟨l, r, '%' :: c, rfl, ['%'], c, rfl, (rule_PERCENT _).mpr rfl, c, [], by simp, ?_, rfl⟩
    rw [matches_rule (n := "COMMENT_CONTENT") rfl]
    exact matches_not.mpr hc

/-- デリミタエスケープは、`{[{]}` の 5 文字。 -/
theorem node_DELIMITER_ESCAPE (w : List Char) :
    Matches (.ref "DELIMITER_ESCAPE") w ↔ w = ['{', '[', '{', ']', '}'] := by
  rw [matches_rule (n := "DELIMITER_ESCAPE") rfl]
  unfold_rule
  rw [matches_seq]; simp only [SeqM]
  constructor
  · rintro ⟨a, b, rfl, ha, c, d, rfl, hc, e, f, rfl, he, rfl⟩
    rw [rule_OPEN] at ha; subst ha
    rw [rule_CLOSE] at he; subst he
    rw [matches_rule (n := "LBRACE") rfl] at hc
    have := (matches_lit.mp hc); subst this
    rfl
  · rintro rfl
    refine ⟨['{', '['], ['{', ']', '}'], rfl, (rule_OPEN _).mpr rfl, ['{'], [']', '}'], rfl, ?_,
      [']', '}'], [], rfl, (rule_CLOSE _).mpr rfl, rfl⟩
    rw [matches_rule (n := "LBRACE") rfl]
    exact matches_lit.mpr rfl

end Natsuzora
