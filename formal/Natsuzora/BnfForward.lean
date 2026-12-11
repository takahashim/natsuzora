import Natsuzora.BnfDocProofs
import Natsuzora.PrimSpec
import Natsuzora.EndToEnd
import Natsuzora.Independent

/-! 文法の値（`bnf.md` の文法ブロック）が受理する入力は、字句規則と文法に合う（引数名の重複の禁止を除く）。

`BnfDocProofs.lean` は逆向き（`bnf_of_loads`）を示した。ここでは、`TEMPLATE` の導出から、字句規則に合うトークン列を作る。 -/

namespace Natsuzora

/-! ### タグの内側に現れる文字 -/

/-- タグの内側（`{[` と `]}` のあいだ、空白制御の `-` を除く）に現れる文字。 -/
def TagChar (c : Char) : Prop :=
  isWs c = true ∨ isIdChar c = true ∨ c = '.' ∨ c = '?' ∨ c = '!' ∨ c = '#' ∨ c = '/' ∨ c = '='

theorem tagChar_ne {c : Char} (h : TagChar c) : c ≠ '-' ∧ c ≠ ']' ∧ c ≠ '{' ∧ c ≠ '}' := by
  rcases h with h | h | h | h | h | h | h | h <;> subst_vars <;>
    first
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hc <;> subst hc <;> simp [isWs, isIdChar, isAlpha] at h)
    | decide

theorem ws_tagChar {w : List Char} (h : IsWsOpt w) : ∀ c ∈ w, TagChar c :=
  fun c hc => Or.inl (h c hc)

theorem ident_tagChar {s : List Char} (h : IsIdent s) : ∀ c ∈ s, TagChar c := by
  obtain ⟨⟨a, r, rfl, ha, hr⟩, _⟩ := h
  intro c hc
  simp at hc
  rcases hc with rfl | hc
  · exact Or.inr (Or.inl (by simp [isIdChar, ha]))
  · exact Or.inr (Or.inl (hr c hc))

theorem nameSeg_tagChar {s : List Char} (h : IsNameSeg s) : ∀ c ∈ s, TagChar c := by
  obtain ⟨a, r, rfl, ha, hr⟩ := h
  intro c hc
  simp at hc
  rcases hc with rfl | hc
  · exact Or.inr (Or.inl (by simp [isIdChar, ha]))
  · exact Or.inr (Or.inl (hr c hc))

theorem path_tagChar {w : List Char} {p : Path} (h : PathGram w p) : ∀ c ∈ w, TagChar c := by
  induction h with
  | one s hs => exact ident_tagChar hs
  | cons s r p hs _ ih =>
    simp only [List.forall_mem_append, List.forall_mem_cons, and_assoc]
    exact ⟨ident_tagChar hs, by simp [TagChar], ih⟩

theorem mod_tagChar {w : List Char} {m : Modifier} (h : ModGram w m) : ∀ c ∈ w, TagChar c := by
  cases h <;> simp [TagChar]

theorem name_tagChar {w : List Char} (h : NameGram w) : ∀ c ∈ w, TagChar c := by
  induction h with
  | one s hs =>
    simp only [List.forall_mem_cons]
    exact ⟨by simp [TagChar], nameSeg_tagChar hs⟩
  | cons s r hs _ ih =>
    simp only [List.forall_mem_append, List.forall_mem_cons, and_assoc]
    exact ⟨by simp [TagChar], nameSeg_tagChar hs, ih⟩

theorem arg_tagChar {w : List Char} {kv : String × Path} (h : ArgGram w kv) : ∀ c ∈ w, TagChar c := by
  cases h with
  | mk k w1 w2 pc p hk h1 h2 hp =>
    simp only [List.forall_mem_append, List.forall_mem_cons, and_assoc]
    exact ⟨ident_tagChar hk, ws_tagChar h1, by simp [TagChar], ws_tagChar h2, path_tagChar hp⟩

theorem args_tagChar {w : List Char} {kvs : List (String × Path)} (h : ArgsGram w kvs) :
    ∀ c ∈ w, TagChar c := by
  induction h with
  | nil => simp
  | cons w a r kv kvs hw ha _ ih =>
    simp only [List.forall_mem_append, and_assoc]
    exact ⟨ws_tagChar hw.2, arg_tagChar ha, ih⟩

theorem path_ne {w : List Char} {p : Path} (h : PathGram w p) : w ≠ [] := by
  cases h with
  | one s hs => obtain ⟨⟨a, r, rfl, _⟩, _⟩ := hs; simp
  | cons s r p hs _ => obtain ⟨⟨a, r', rfl, _⟩, _⟩ := hs; simp

theorem kw_tagChar (s : String) (h : ∀ c ∈ s.toList, isIdChar c = true) : ∀ c ∈ s.toList, TagChar c :=
  fun c hc => Or.inr (Or.inl (h c hc))

/-- タグの内側は、空でなく、`TagChar` の文字だけでできている。 -/
theorem tagGram_chars {m : List Char} {t : Tag} (h : TagGram m t) :
    m ≠ [] ∧ ∀ c ∈ m, TagChar c := by
  have kwi := kw_tagChar "if" (by decide)
  have kwu := kw_tagChar "unless" (by decide)
  have kwe := kw_tagChar "else" (by decide)
  have kwh := kw_tagChar "each" (by decide)
  have kwa := kw_tagChar "as" (by decide)
  have kws := kw_tagChar "unsecure" (by decide)
  have kwn := kw_tagChar "include" (by decide)
  cases h with
  | var w1 pc mc w2 p mo h1 h2 h3 h4 =>
    refine ⟨?_, ?_⟩
    · intro h; have := path_ne h2; simp at h; exact this h.2.1
    · simp only [List.forall_mem_append, and_assoc]
      exact ⟨ws_tagChar h1, path_tagChar h2, mod_tagChar h3, ws_tagChar h4⟩
  | unsecure w1 pc w2 p h1 h2 h3 =>
    refine ⟨by simp, ?_⟩
    simp only [List.forall_mem_append, List.forall_mem_cons, and_assoc]
    exact ⟨by simp [TagChar], kws, ws_tagChar h1.2, path_tagChar h2, ws_tagChar h3⟩
  | ifOpen w1 w2 pc w3 p h1 h2 h3 h4 =>
    refine ⟨by simp, ?_⟩
    simp only [List.forall_mem_append, List.forall_mem_cons, and_assoc]
    exact ⟨by simp [TagChar], ws_tagChar h1, kwi, ws_tagChar h2.2, path_tagChar h3, ws_tagChar h4⟩
  | elseTag w1 w2 h1 h2 =>
    refine ⟨by simp, ?_⟩
    simp only [List.forall_mem_append, List.forall_mem_cons, and_assoc]
    exact ⟨by simp [TagChar], ws_tagChar h1, kwe, ws_tagChar h2⟩
  | ifClose w1 w2 h1 h2 =>
    refine ⟨by simp, ?_⟩
    simp only [List.forall_mem_append, List.forall_mem_cons, and_assoc]
    exact ⟨by simp [TagChar], ws_tagChar h1, kwi, ws_tagChar h2⟩
  | unlessOpen w1 w2 pc w3 p h1 h2 h3 h4 =>
    refine ⟨by simp, ?_⟩
    simp only [List.forall_mem_append, List.forall_mem_cons, and_assoc]
    exact ⟨by simp [TagChar], ws_tagChar h1, kwu, ws_tagChar h2.2, path_tagChar h3, ws_tagChar h4⟩
  | unlessClose w1 w2 h1 h2 =>
    refine ⟨by simp, ?_⟩
    simp only [List.forall_mem_append, List.forall_mem_cons, and_assoc]
    exact ⟨by simp [TagChar], ws_tagChar h1, kwu, ws_tagChar h2⟩
  | eachOpen w1 w2 pc w3 w4 ic w5 p h1 h2 h3 h4 h5 h6 h7 =>
    refine ⟨by simp, ?_⟩
    simp only [List.forall_mem_append, List.forall_mem_cons, and_assoc]
    exact ⟨by simp [TagChar], ws_tagChar h1, kwh, ws_tagChar h2.2, path_tagChar h3,
      ws_tagChar h4.2, kwa, ws_tagChar h5.2, ident_tagChar h6, ws_tagChar h7⟩
  | eachClose w1 w2 h1 h2 =>
    refine ⟨by simp, ?_⟩
    simp only [List.forall_mem_append, List.forall_mem_cons, and_assoc]
    exact ⟨by simp [TagChar], ws_tagChar h1, kwh, ws_tagChar h2⟩
  | «include» w1 nc ac w2 args h1 h2 h3 h4 h5 =>
    refine ⟨by simp, ?_⟩
    simp only [List.forall_mem_append, List.forall_mem_cons, and_assoc]
    exact ⟨by simp [TagChar], kwn, ws_tagChar h1.2, name_tagChar h2, args_tagChar h3, ws_tagChar h5⟩

/-- タグの内側の形（`include` は、引数名の重複の禁止を除く）。 -/
def TagShape (m : List Char) : Tag → Prop
  | .include name args => IncludeShape m name args
  | t => TagGram m t

theorem tagShape_of_gram {m : List Char} {t : Tag} (h : TagGram m t) : TagShape m t := by
  cases t with
  | «include» name args => exact ((tagGram_include_iff _ _ _).mp h).1
  | _ => exact h

theorem includeShape_chars {m : List Char} {name : String} {args : List (String × Path)}
    (h : IncludeShape m name args) : m ≠ [] ∧ ∀ c ∈ m, TagChar c := by
  obtain ⟨w1, nc, ac, w2, rfl, h1, h2, h3, h4, rfl⟩ := h
  have kwn := kw_tagChar "include" (by decide)
  refine ⟨by simp, ?_⟩
  simp only [List.forall_mem_append, List.forall_mem_cons, and_assoc]
  exact ⟨by simp [TagChar], kwn, ws_tagChar h1.2, name_tagChar h2, args_tagChar h3, ws_tagChar h4⟩

theorem tagShape_chars {m : List Char} {t : Tag} (h : TagShape m t) : m ≠ [] ∧ ∀ c ∈ m, TagChar c := by
  cases t with
  | «include» name args => exact includeShape_chars h
  | var p mo => exact tagGram_chars h
  | unsecure p => exact tagGram_chars h
  | ifOpen p => exact tagGram_chars h
  | elseTag => exact tagGram_chars h
  | ifClose => exact tagGram_chars h
  | unlessOpen p => exact tagGram_chars h
  | unlessClose => exact tagGram_chars h
  | eachOpen p name => exact tagGram_chars h
  | eachClose => exact tagGram_chars h

theorem tagBody_chars (l r : Bool) {m : List Char} (hm : ∀ c ∈ m, TagChar c) :
    ∀ c ∈ tagBody l r m, c = '-' ∨ TagChar c := by
  intro c hc
  simp only [tagBody, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · left; by_cases hl : l = true <;> simp [hl] at hc <;> exact hc
  · right; exact hm c hc
  · left; by_cases hr : r = true <;> simp [hr] at hc <;> exact hc

/-- タグの内側が、字句規則に合うトークンになる。 -/
theorem tokOk_tag (l r : Bool) {m : List Char} (hm : m ≠ [] ∧ ∀ c ∈ m, TagChar c) :
    TokOk (.tag l r m) := by
  obtain ⟨hne, hall⟩ := hm
  have hm0 : ∀ c ∈ m, c ≠ '-' ∧ c ≠ ']' ∧ c ≠ '{' ∧ c ≠ '}' := fun c hc => tagChar_ne (hall c hc)
  refine ⟨?_, ?_, ?_⟩
  · intro p q hq
    have hmem : ']' ∈ tagBody l r m := by rw [hq]; simp
    rcases tagBody_chars l r hall _ hmem with h | h
    · cases h
    · exact (tagChar_ne h).2.1 rfl
  · cases m with
    | nil => exact absurd rfl hne
    | cons x m' =>
      have hx := hm0 x (by simp)
      have hh : ∀ (rest : List Char) (rr : List Char), (x :: m') ++ rest ≠ '-' :: rr := by
        intro rest rr h; simp at h; exact hx.1 h.1
      have he : ∀ rr : List Char, x :: m' ≠ rr ++ ['-'] := by
        intro rr hrr
        have hl := congrArg List.getLast? hrr
        have hmem : '-' ∈ x :: m' := by
          have : (x :: m').getLast? = some '-' := by simpa using hl
          exact List.mem_of_getLast? this
        exact (hm0 _ hmem).1 rfl
      cases l <;> cases r
      · refine ⟨x :: m', ?_, ?_⟩
        · simpa [tagBody] using DashLeft.plain (x :: m') (by simpa using hh [])
        · exact DashRight.plain _ he
      · refine ⟨x :: m' ++ ['-'], ?_, ?_⟩
        · simpa [tagBody] using DashLeft.plain (x :: m' ++ ['-']) (hh ['-'])
        · exact DashRight.dash (x :: m')
      · refine ⟨x :: m', ?_, ?_⟩
        · simpa [tagBody] using DashLeft.dash (x :: m')
        · exact DashRight.plain _ he
      · refine ⟨x :: m' ++ ['-'], ?_, ?_⟩
        · simpa [tagBody] using DashLeft.dash (x :: m' ++ ['-'])
        · exact DashRight.dash (x :: m')
  · intro h
    have hmem : ∀ c ∈ tagBody l r m, c ≠ '{' := by
      intro c hc
      rcases tagBody_chars l r hall c hc with h | h
      · subst h; decide
      · exact (tagChar_ne h).2.2.1
    have : '{' ∈ tagBody l r m := by rw [h]; simp
    exact hmem _ this rfl

/-! ### トークン列の組み立て -/

/-- 字句規則に合うトークン列に分かれる。 -/
def Lx (w : List Char) (toks : List Tok) : Prop := WFToks toks ∧ unlex toks = w

theorem encText_append_nc : ∀ (a b : List Char), NC a → b.head? ≠ some '[' →
    encText (a ++ b) = a ++ encText b
  | [], b, _, _ => by simp [encText]
  | c :: a', b, ha, hb => by
    have hnc' : NC a' := fun p q h => ha (c :: p) q (by simp [h])
    have hcond : ¬(c = '{' ∧ (a' ++ b).head? = some '[') := by
      rintro ⟨rfl, h2⟩
      cases a' with
      | nil => simp at h2; exact hb h2
      | cons y a'' =>
        simp at h2; subst h2
        exact ha [] a'' (by simp)
    rw [List.cons_append, encText_cons_ne _ _ hcond, encText_append_nc a' b hnc' hb]
    simp

theorem wf_append_junction : ∀ (a b : List Tok), WFToks a → WFToks b →
    (∀ x y, a.getLast? = some x → b.head? = some y → ¬(x.isText = true ∧ y.isText = true)) →
    WFToks (a ++ b)
  | [], b, _, hb, _ => by simpa using hb
  | [t], b, ha, hb, hj => by
    cases b with
    | nil => simpa using ha
    | cons t2 b' => exact ⟨ha, hj t t2 rfl rfl, hb⟩
  | t1 :: t2 :: a', b, ha, hb, hj =>
    ⟨ha.1, ha.2.1, wf_append_junction (t2 :: a') b ha.2.2 hb
      (by intro x y hx hy; exact hj x y (by simpa [List.getLast?_cons_cons] using hx) hy)⟩

theorem lx_append {w1 w2 : List Char} {t1 t2 : List Tok} (h1 : Lx w1 t1) (h2 : Lx w2 t2)
    (hj : ∀ x y, t1.getLast? = some x → t2.head? = some y → ¬(x.isText = true ∧ y.isText = true)) :
    Lx (w1 ++ w2) (t1 ++ t2) :=
  ⟨wf_append_junction _ _ h1.1 h2.1 hj, by rw [unlex_append, h1.2, h2.2]⟩

/-- 先頭に、文字列 `s0`（トークンのテキストの前に足す）を足す。`u` は、その、ソースでの書き方。 -/
theorem prepend_enc {s0 u : List Char} {Free : Prop} (hne : s0 ≠ [])
    (henc : ∀ s : List Char, (Free ∨ s.head? ≠ some '[') → encText (s0 ++ s) = u ++ encText s)
    {w : List Char} {toks : List Tok} (hlx : Lx w toks) (hh : Free ∨ w.head? ≠ some '[') :
    ∃ toks0, Lx (u ++ w) toks0 ∧ tokTags toks0 = tokTags toks := by
  obtain ⟨hwf, rfl⟩ := hlx
  have hu0 : encText s0 = u := by
    have h := henc [] (Or.inr (by simp))
    simpa [encText] using h
  have hok : TokOk (.text (String.ofList s0)) := by simpa [TokOk] using hne
  cases toks with
  | nil =>
    exact ⟨[.text (String.ofList s0)], ⟨hok, by simp [unlex, unlexTok, hu0]⟩, by simp [tokTags]⟩
  | cons t rest =>
    cases t with
    | text s =>
      have hs : s.toList ≠ [] := wf_head hwf
      obtain ⟨x, t', hxt⟩ : ∃ x t', s.toList = x :: t' := by
        cases h : s.toList with
        | nil => exact absurd h hs
        | cons x t' => exact ⟨x, t', rfl⟩
      have hhd : Free ∨ s.toList.head? ≠ some '[' := by
        rcases hh with hh | hh
        · exact Or.inl hh
        · right
          rw [hxt]
          simpa [unlex, unlexTok, hxt, encText_head] using hh
      have hne2 : s0 ++ s.toList ≠ [] := fun h => hne (List.append_eq_nil_iff.mp h).1
      have hok2 : TokOk (.text (String.ofList (s0 ++ s.toList))) := by
        show (String.ofList (s0 ++ s.toList)).toList ≠ []
        rw [String.toList_ofList]; exact hne2
      refine ⟨.text (String.ofList (s0 ++ s.toList)) :: rest, ⟨?_, ?_⟩, by simp [tokTags]⟩
      · cases rest with
        | nil => exact hok2
        | cons t2 r2 => exact ⟨hok2, hwf.2.1, hwf.2.2⟩
      · simp [unlex, unlexTok, henc s.toList hhd, List.append_assoc]
    | tag l r m =>
      refine ⟨.text (String.ofList s0) :: .tag l r m :: rest, ⟨?_, ?_⟩, by simp [tokTags]⟩
      · exact ⟨hok, by simp [Tok.isText], hwf⟩
      · simp [unlex, unlexTok, hu0]

theorem prepend_text {t0 w : List Char} {toks : List Tok} (hnc : NC t0) (hne : t0 ≠ [])
    (hlx : Lx w toks) (hh : w.head? ≠ some '[') :
    ∃ toks0, Lx (t0 ++ w) toks0 ∧ tokTags toks0 = tokTags toks :=
  prepend_enc (Free := False) hne
    (fun s hs => encText_append_nc t0 s hnc (hs.resolve_left id)) hlx (Or.inr hh)

theorem prepend_esc {w : List Char} {toks : List Tok} (hlx : Lx w toks) :
    ∃ toks0, Lx (['{', '[', '{', ']', '}'] ++ w) toks0 ∧ tokTags toks0 = tokTags toks :=
  prepend_enc (Free := True) (s0 := ['{', '[']) (by simp) (fun s _ => by simp [encText]) hlx
    (Or.inl trivial)

theorem tagChar_ne_percent {c : Char} (h : TagChar c) : c ≠ '%' := by
  intro hc; subst hc
  simp [TagChar, isWs, isIdChar, isAlpha] at h

theorem notComment {m : List Char} (hm : m ≠ [] ∧ ∀ c ∈ m, TagChar c) : m.head? ≠ some '%' := by
  obtain ⟨hne, hall⟩ := hm
  cases m with
  | nil => exact absurd rfl hne
  | cons x m' =>
    simp only [List.head?_cons, ne_eq, Option.some.injEq]
    exact tagChar_ne_percent (hall x (by simp))

/-- 先頭と末尾が、タグのトークン。 -/
def TagEnds (toks : List Tok) : Prop :=
  (∃ x, toks.head? = some x ∧ x.isText = false) ∧ (∃ y, toks.getLast? = some y ∧ y.isText = false)

/-- タグ 1 つの `TAG_NODE`：エスケープか、タグで始まりタグで終わるトークン列。 -/
def NodeTok (n : List Char) : Prop :=
  n = ['{', '[', '{', ']', '}'] ∨
    ∃ tn, Lx n tn ∧ NodesT TagShape (tokTags tn) ∧ TagEnds tn

theorem nodeTok_single {l r : Bool} {m n : List Char} {t : Tag} (hn : n = unlexTok (.tag l r m))
    (hs : TagShape m t) (hN : NodesT TagShape [m]) : NodeTok n := by
  right
  refine ⟨[.tag l r m], ⟨tokOk_tag l r (tagShape_chars hs), by simp [unlex, hn]⟩, ?_, ?_⟩
  · rw [tokTags_tag _ (notComment (tagShape_chars hs))]
    simpa [tokTags] using hN
  · exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-! ### コメントとエスケープ -/

theorem noclose_cons {x : Char} {s : List Char} (hx : x ≠ ']') (h : NoClose s) : NoClose (x :: s) := by
  intro p q hq
  cases p with
  | nil => simp at hq; exact hx hq.1
  | cons y p' => simp at hq; exact h p' q hq.2

theorem noclose_snoc {e : Char} {s : List Char} (he : e ≠ '}') (h : NoClose s) :
    NoClose (s ++ [e]) := by
  intro p q hq
  rcases List.eq_nil_or_concat q with rfl | ⟨L, b, rfl⟩
  · have := congrArg List.getLast? hq
    simp at this
    exact he this
  · have hq' : s ++ [e] = (p ++ ']' :: '}' :: L) ++ [b] := by simpa [List.append_assoc] using hq
    have := List.append_inj_left' hq' (by simp)
    exact h p L this

theorem noclose_comment (l r : Bool) (c : List Char) (hcl : ∀ p q, c ≠ p ++ "]}".toList ++ q) :
    NoClose (tagBody l r ('%' :: c)) := by
  have hc : NoClose c := fun p q h => hcl p q (by simpa using h)
  have h1 : NoClose ('%' :: c) := noclose_cons (by decide) hc
  cases l <;> cases r
  · simpa [tagBody] using h1
  · simpa [tagBody] using noclose_snoc (by decide) h1
  · simpa [tagBody] using noclose_cons (by decide) h1
  · simpa [tagBody] using noclose_cons (by decide) (noclose_snoc (by decide) h1)

theorem splitSpec_head {body : List Char} {l r : Bool} {inner rest : List Char}
    (hs : SplitSpec body l r inner) (h : body = '-' :: '%' :: rest ∨ body = '%' :: rest) :
    inner.head? = some '%' := by
  obtain ⟨b1, hdl, hdr⟩ := hs
  have hb1 : b1.head? = some '%' := by
    cases hdl with
    | dash r0 =>
      rcases h with h | h
      · simp at h; rw [h]; simp
      · simp at h
    | plain b hb =>
      rcases h with h | h
      · exact absurd h (hb _)
      · rw [h]; simp
  cases hdr with
  | dash =>
    cases inner with
    | nil => simp at hb1
    | cons x r1 => simpa using hb1
  | plain b hb => exact hb1

/-- コメントは、タグで始まりタグで終わるトークン列（タグのうち、項目にならないもの）。 -/
theorem nodeTok_comment {n : List Char} (h : Matches (.ref "COMMENT") n) : NodeTok n := by
  obtain ⟨l, r, c, rfl, hcl⟩ := (node_COMMENT n).mp h
  obtain ⟨l', r', inner, hsp⟩ : ∃ l' r' inner, splitTrim (tagBody l r ('%' :: c)) = (l', r', inner) :=
    ⟨_, _, _, rfl⟩
  have hb := splitTrim_tagBody _ l' r' inner hsp
  have hss := (splitTrim_iff _ _ _ _).mp hsp
  have hhead : inner.head? = some '%' := by
    refine splitSpec_head (rest := c ++ (if r then ['-'] else [])) hss ?_
    cases l <;> simp [tagBody]
  right
  refine ⟨[.tag l' r' inner], ⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [hb]; exact noclose_comment l r c hcl
    · rw [hb]; exact hss
    · rw [hb]
      intro hq
      have : '%' ∈ tagBody l r ('%' :: c) := by simp [tagBody]
      rw [hq] at this
      simp at this
  · simp [unlex, unlexTok, hb]
  · rw [tokTags_comment _ hhead]; exact NodesT.nil
  · exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

theorem nodeTok_escape {n : List Char} (h : Matches (.ref "DELIMITER_ESCAPE") n) : NodeTok n :=
  Or.inl ((node_DELIMITER_ESCAPE _).mp h)

/-! ### ブロックと `NODES` -/

theorem nodesT_append {P : List Char → Tag → Prop} {a b : List (List Char)}
    (ha : NodesT P a) (hb : NodesT P b) : NodesT P (a ++ b) := by
  induction ha with
  | nil => simpa using hb
  | var inner p mo rest hv _ ih => exact NodesT.var inner p mo _ hv ih
  | unsecure inner p rest hv _ ih => exact NodesT.unsecure inner p _ hv ih
  | «include» inner name args rest hv _ ih => exact NodesT.include inner name args _ hv ih
  | ifBlk oi p body ci rest ho hb' hc hr ihb ihr =>
    simpa [List.append_assoc] using NodesT.ifBlk oi p body ci _ ho hb' hc ihr
  | ifElse oi p b1 ei b2 ci rest ho h1 he h2 hc hr ih1 ih2 ihr =>
    simpa [List.append_assoc] using NodesT.ifElse oi p b1 ei b2 ci _ ho h1 he h2 hc ihr
  | unlessBlk oi p body ci rest ho hb' hc hr ihb ihr =>
    simpa [List.append_assoc] using NodesT.unlessBlk oi p body ci _ ho hb' hc ihr
  | eachBlk oi p name body ci rest ho hb' hc hr ihb ihr =>
    simpa [List.append_assoc] using NodesT.eachBlk oi p name body ci _ ho hb' hc ihr

theorem lx_tag {l r : Bool} {m : List Char} (h : TokOk (.tag l r m)) :
    Lx (unlexTok (.tag l r m)) [.tag l r m] := ⟨h, by simp [unlex]⟩

theorem lx_wrap {l r lc rc : Bool} {m mc c : List Char} {tc : List Tok}
    (h1 : TokOk (.tag l r m)) (h2 : TokOk (.tag lc rc mc)) (hc : Lx c tc) :
    Lx (unlexTok (.tag l r m) ++ (c ++ unlexTok (.tag lc rc mc)))
      (.tag l r m :: (tc ++ [.tag lc rc mc])) := by
  have a := lx_append hc (lx_tag h2) (by intro x y _ hy; simp at hy; subst hy; simp [Tok.isText])
  have b := lx_append (lx_tag h1) a (by intro x y hx _; simp at hx; subst hx; simp [Tok.isText])
  simpa using b

theorem tagEnds_wrap (l r lc rc : Bool) (m mc : List Char) (tc : List Tok) :
    TagEnds (.tag l r m :: (tc ++ [.tag lc rc mc])) := by
  refine ⟨⟨.tag l r m, rfl, rfl⟩, ⟨.tag lc rc mc, ?_, rfl⟩⟩
  rw [← List.cons_append, List.getLast?_append]
  simp

theorem tag_ok_of_gram {l r : Bool} {m : List Char} {t : Tag} (h : TagGram m t) :
    TokOk (.tag l r m) := tokOk_tag l r (tagGram_chars h)

theorem tokTags_wrap {l r lc rc : Bool} {m mc : List Char} {tm tmc : Tag} (hm : TagGram m tm)
    (hmc : TagGram mc tmc) (tc : List Tok) :
    tokTags (.tag l r m :: (tc ++ [.tag lc rc mc])) = m :: (tokTags tc ++ [mc]) := by
  rw [tokTags_tag _ (notComment (tagGram_chars hm)), tokTags_append]
  have h1 : tokTags [Tok.tag lc rc mc] = mc :: tokTags [] :=
    tokTags_tag [] (notComment (tagGram_chars hmc))
  have h2 : tokTags ([] : List Tok) = [] := rfl
  rw [h1, h2]

/-- 入力の文字列が `NODES` に合うなら、字句規則に合うトークン列に分かれ、タグの並びは文法に合う。 -/
def NodesClaim (w : List Char) : Prop :=
  Matches (.ref "NODES") w → ∃ toks, Lx w toks ∧ NodesT TagShape (tokTags toks)

theorem if_block_out {w : List Char}
    (IH : ∀ w' : List Char, w'.length < w.length → NodesClaim w')
    (h : Matches (.ref "IF_BLOCK") w) :
    ∃ toks, Lx w toks ∧ NodesT TagShape (tokTags toks) ∧ TagEnds toks := by
  rw [matches_rule (n := "IF_BLOCK") rfl] at h
  simp only [Bnf.a, Bnf.r, Bnf.s, Bnf.t] at h
  rw [matches_seq] at h
  simp only [SeqM] at h
  obtain ⟨a, b, rfl, ha, c, d, rfl, hc, e, f, rfl, he, g, h', rfl, hg, rfl⟩ := h
  obtain ⟨l, r, m, p, rfl, hm⟩ := (node_IF_OPEN _).mp ha
  obtain ⟨lc, rc, mc, rfl, hmc⟩ := (node_IF_CLOSE _).mp hg
  rcases matches_opt.mp he with rfl | he'
  · obtain ⟨tc, hlxc, hNc⟩ := IH c (by simp [unlexTok]; omega) hc
    refine ⟨.tag l r m :: (tc ++ [.tag lc rc mc]), ?_, ?_, tagEnds_wrap _ _ _ _ _ _ _⟩
    · simpa using lx_wrap (tag_ok_of_gram hm) (tag_ok_of_gram hmc) hlxc
    · rw [tokTags_wrap hm hmc]
      exact NodesT.ifBlk m p _ mc [] (tagShape_of_gram hm) hNc (tagShape_of_gram hmc) NodesT.nil
  · rw [matches_rule (n := "IF_ELSE_PART") rfl] at he'
    simp only [Bnf.a, Bnf.r, Bnf.s, Bnf.t] at he'
    rw [matches_seq] at he'
    simp only [SeqM] at he'
    obtain ⟨e1, e2', rfl, he1, e2, d2, rfl, he2, rfl⟩ := he'
    obtain ⟨le, re, me, rfl, hme⟩ := (node_ELSE_OPEN _).mp he1
    obtain ⟨tc, hlxc, hNc⟩ := IH c (by simp [unlexTok]; omega) hc
    obtain ⟨te, hlxe, hNe⟩ := IH e2 (by simp [unlexTok]; omega) he2
    have hElse : Lx (unlexTok (.tag le re me) ++ e2) (.tag le re me :: te) :=
      lx_append (lx_tag (tag_ok_of_gram hme)) hlxe
        (by intro x y hx _; simp at hx; subst hx; simp [Tok.isText])
    have hin : Lx (c ++ (unlexTok (.tag le re me) ++ e2)) (tc ++ .tag le re me :: te) :=
      lx_append hlxc hElse (by intro x y _ hy; simp at hy; subst hy; simp [Tok.isText])
    refine ⟨.tag l r m :: ((tc ++ .tag le re me :: te) ++ [.tag lc rc mc]), ?_, ?_,
      tagEnds_wrap _ _ _ _ _ _ _⟩
    · simpa [List.append_assoc] using lx_wrap (tag_ok_of_gram hm) (tag_ok_of_gram hmc) hin
    · rw [tokTags_wrap hm hmc, tokTags_append, tokTags_tag _ (notComment (tagGram_chars hme))]
      simpa [List.append_assoc] using
        NodesT.ifElse m p _ me _ mc [] (tagShape_of_gram hm) hNc (tagShape_of_gram hme) hNe
          (tagShape_of_gram hmc) NodesT.nil

theorem unless_block_out {w : List Char}
    (IH : ∀ w' : List Char, w'.length < w.length → NodesClaim w')
    (h : Matches (.ref "UNLESS_BLOCK") w) :
    ∃ toks, Lx w toks ∧ NodesT TagShape (tokTags toks) ∧ TagEnds toks := by
  rw [matches_rule (n := "UNLESS_BLOCK") rfl] at h
  simp only [Bnf.a, Bnf.r, Bnf.s, Bnf.t] at h
  rw [matches_seq] at h
  simp only [SeqM] at h
  obtain ⟨a, b, rfl, ha, c, d, rfl, hc, g, h', rfl, hg, rfl⟩ := h
  obtain ⟨l, r, m, p, rfl, hm⟩ := (node_UNLESS_OPEN _).mp ha
  obtain ⟨lc, rc, mc, rfl, hmc⟩ := (node_UNLESS_CLOSE _).mp hg
  obtain ⟨tc, hlxc, hNc⟩ := IH c (by simp [unlexTok]; omega) hc
  refine ⟨.tag l r m :: (tc ++ [.tag lc rc mc]), ?_, ?_, tagEnds_wrap _ _ _ _ _ _ _⟩
  · simpa using lx_wrap (tag_ok_of_gram hm) (tag_ok_of_gram hmc) hlxc
  · rw [tokTags_wrap hm hmc]
    exact NodesT.unlessBlk m p _ mc [] (tagShape_of_gram hm) hNc (tagShape_of_gram hmc) NodesT.nil

theorem each_block_out {w : List Char}
    (IH : ∀ w' : List Char, w'.length < w.length → NodesClaim w')
    (h : Matches (.ref "EACH_BLOCK") w) :
    ∃ toks, Lx w toks ∧ NodesT TagShape (tokTags toks) ∧ TagEnds toks := by
  rw [matches_rule (n := "EACH_BLOCK") rfl] at h
  simp only [Bnf.a, Bnf.r, Bnf.s, Bnf.t] at h
  rw [matches_seq] at h
  simp only [SeqM] at h
  obtain ⟨a, b, rfl, ha, c, d, rfl, hc, g, h', rfl, hg, rfl⟩ := h
  obtain ⟨l, r, m, p, name, rfl, hm⟩ := (node_EACH_OPEN _).mp ha
  obtain ⟨lc, rc, mc, rfl, hmc⟩ := (node_EACH_CLOSE _).mp hg
  obtain ⟨tc, hlxc, hNc⟩ := IH c (by simp [unlexTok]; omega) hc
  refine ⟨.tag l r m :: (tc ++ [.tag lc rc mc]), ?_, ?_, tagEnds_wrap _ _ _ _ _ _ _⟩
  · simpa using lx_wrap (tag_ok_of_gram hm) (tag_ok_of_gram hmc) hlxc
  · rw [tokTags_wrap hm hmc]
    exact NodesT.eachBlk m p name _ mc [] (tagShape_of_gram hm) hNc (tagShape_of_gram hmc) NodesT.nil

theorem tagNode_tok {w n : List Char}
    (IH : ∀ w' : List Char, w'.length < w.length → NodesClaim w')
    (hlen : n.length ≤ w.length) (h : Matches (.ref "TAG_NODE") n) : NodeTok n := by
  have IH' : ∀ w' : List Char, w'.length < n.length → NodesClaim w' :=
    fun w' hw' => IH w' (Nat.lt_of_lt_of_le hw' hlen)
  rw [matches_rule (n := "TAG_NODE") rfl] at h
  simp only [Bnf.a, Bnf.r, Bnf.s, Bnf.t] at h
  rw [matches_alt] at h
  obtain ⟨e, hmem, hm⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨l, r, m, p, mo, hn, hv⟩ := (node_VAR _).mp hm
    exact nodeTok_single hn (tagShape_of_gram hv)
      (NodesT.var m p mo [] (tagShape_of_gram hv) NodesT.nil)
  · exact Or.inr (if_block_out IH' hm)
  · exact Or.inr (unless_block_out IH' hm)
  · exact Or.inr (each_block_out IH' hm)
  · obtain ⟨l, r, m, p, hn, hv⟩ := (node_UNSECURE _).mp hm
    exact nodeTok_single hn (tagShape_of_gram hv)
      (NodesT.unsecure m p [] (tagShape_of_gram hv) NodesT.nil)
  · obtain ⟨l, r, m, name, args, hn, hs⟩ := (node_INCLUDE _).mp hm
    exact nodeTok_single (t := .include name args) hn hs (NodesT.include m name args [] hs NodesT.nil)
  · exact nodeTok_comment hm
  · exact nodeTok_escape hm

theorem nodeTok_head {n : List Char} (h : NodeTok n) : n.head? = some '{' := by
  rcases h with rfl | ⟨tn, ⟨_, hu⟩, _, ⟨x, hx, hxt⟩, _⟩
  · simp
  · cases tn with
    | nil => simp at hx
    | cons t rest =>
      simp at hx; subst hx
      cases t with
      | text s => simp [Tok.isText] at hxt
      | tag l r m => rw [← hu]; simp [unlex, unlexTok]

theorem len_le_flatten {α : Type} : ∀ (L : List (List α)) (x : List α), x ∈ L → x.length ≤ L.flatten.length
  | [], x, h => by simp at h
  | y :: L, x, h => by
    rw [List.mem_cons] at h
    rcases h with rfl | h
    · rw [List.flatten_cons, List.length_append]; omega
    · have := len_le_flatten L x h
      rw [List.flatten_cons, List.length_append]; omega

theorem pieces_tokens : ∀ (ps : List (List Char × List Char)),
    (∀ p ∈ ps, NodeTok p.1 ∧ NC p.2) → ∀ t0 : List Char, NC t0 →
    ∃ toks, Lx (t0 ++ (ps.map fun p => p.1 ++ p.2).flatten) toks ∧ NodesT TagShape (tokTags toks)
  | [], _, t0, hnc => by
    by_cases ht : t0 = []
    · subst ht; exact ⟨[], ⟨trivial, rfl⟩, NodesT.nil⟩
    · refine ⟨[.text (String.ofList t0)], ⟨?_, ?_⟩, ?_⟩
      · show (String.ofList t0).toList ≠ []
        rw [String.toList_ofList]; exact ht
      · simp [unlex, unlexTok, encText_id t0 (fun p q h => hnc p q (by simpa using h))]
      · simpa [tokTags] using NodesT.nil
  | (n, t) :: ps', hall, t0, hnc => by
    obtain ⟨hn, hnct⟩ := hall (n, t) (by simp)
    obtain ⟨toks', hl', hN'⟩ := pieces_tokens ps' (fun p hp => hall p (by simp [hp])) t hnct
    have hhead := nodeTok_head hn
    have key : ∃ tk, Lx (n ++ (t ++ (ps'.map fun p => p.1 ++ p.2).flatten)) tk ∧
        NodesT TagShape (tokTags tk) := by
      rcases hn with rfl | ⟨tn, hln, hNn, hEn⟩
      · obtain ⟨tk, hlk, hk⟩ := prepend_esc hl'
        exact ⟨tk, hlk, by rw [hk]; exact hN'⟩
      · refine ⟨tn ++ toks', lx_append hln hl' ?_, ?_⟩
        · intro x y hx _
          obtain ⟨z, hz, hzt⟩ := hEn.2
          rw [hz] at hx
          simp at hx; subst hx
          simp [hzt]
        · rw [tokTags_append]; exact nodesT_append hNn hN'
    obtain ⟨tk, hlk, hNk⟩ := key
    by_cases ht0 : t0 = []
    · subst ht0
      refine ⟨tk, ?_, hNk⟩
      simpa [List.append_assoc] using hlk
    · have hh : (n ++ (t ++ (ps'.map fun p => p.1 ++ p.2).flatten)).head? ≠ some '[' := by
        cases n with
        | nil => simp at hhead
        | cons c cs => simp at hhead; subst hhead; simp
      obtain ⟨tk2, hlk2, hk2⟩ := prepend_text hnc ht0 hlk hh
      refine ⟨tk2, ?_, by rw [hk2]; exact hNk⟩
      simpa [List.append_assoc] using hlk2

theorem nodes_claim {w : List Char}
    (IH : ∀ w' : List Char, w'.length < w.length → NodesClaim w') : NodesClaim w := by
  intro h
  obtain ⟨t0, ps, rfl, hnc, hps⟩ := (rule_NODES_form _).mp h
  have hall : ∀ p ∈ ps, NodeTok p.1 ∧ NC p.2 := by
    intro p hp
    refine ⟨tagNode_tok IH ?_ (hps p hp).1, (hps p hp).2⟩
    have := len_le_flatten (ps.map fun p => p.1 ++ p.2) (p.1 ++ p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    simp only [List.length_append] at this ⊢
    omega
  exact pieces_tokens ps hall t0 hnc

theorem nodes_forward : ∀ w : List Char, NodesClaim w
  | w => nodes_claim (fun w' _ => nodes_forward w')
termination_by w => w.length
decreasing_by assumption

/-- 文法の値が受理する入力は、字句規則に合うトークン列に分かれ、タグの並びは文法に合う
（引数名の重複の禁止は除く）。 -/
theorem bnf_forward {src : String} (h : BnfAccepts src) :
    ∃ toks, WFToks toks ∧ unlex toks = src.toList ∧ NodesT TagShape (tokTags toks) := by
  unfold BnfAccepts at h
  rw [matches_rule (n := "TEMPLATE") rfl] at h
  simp only [Bnf.a, Bnf.r, Bnf.s, Bnf.t] at h
  obtain ⟨toks, hl, hN⟩ := nodes_forward _ h
  exact ⟨toks, hl.1, hl.2, hN⟩

/-! ### 受理する（引数名の重複を許す形） -/

theorem nodes_of_nodesT_shape {l : List (List Char)} (h : NodesT TagShape l) :
    ∀ toks : List Tok, WFToks toks → tokTags toks = l → Matches (.ref "NODES") (unlex toks) := by
  induction h with
  | nil =>
    intro toks hwf ht
    simpa using nodes_pre toks hwf ht [] nodes_nil (by simp)
  | var inner p mo rest hv _ ih =>
    intro toks hwf ht
    obtain ⟨pre, fl, fr, post, rfl, hpre, hpost⟩ := tokTags_split_two toks [] inner rest (by simpa using ht)
    have hwpre := wf_append_left _ _ hwf
    have hwpost : WFToks post := wf_tail (wf_append_right pre _ hwf)
    have e : unlex (pre ++ .tag fl fr inner :: post) =
        unlex pre ++ (unlexTok (.tag fl fr inner) ++ unlex post) := by simp [unlex_append, unlex]
    rw [e]
    exact case_gen hwpre hpre (tagNode_of (by simp) ((node_VAR _).mpr ⟨fl, fr, inner, p, mo, rfl, hv⟩))
      (by simp [unlexTok]) (ih post hwpost hpost)
  | unsecure inner p rest hv _ ih =>
    intro toks hwf ht
    obtain ⟨pre, fl, fr, post, rfl, hpre, hpost⟩ := tokTags_split_two toks [] inner rest (by simpa using ht)
    have hwpre := wf_append_left _ _ hwf
    have hwpost : WFToks post := wf_tail (wf_append_right pre _ hwf)
    have e : unlex (pre ++ .tag fl fr inner :: post) =
        unlex pre ++ (unlexTok (.tag fl fr inner) ++ unlex post) := by simp [unlex_append, unlex]
    rw [e]
    exact case_gen hwpre hpre (tagNode_of (by simp) ((node_UNSECURE _).mpr ⟨fl, fr, inner, p, rfl, hv⟩))
      (by simp [unlexTok]) (ih post hwpost hpost)
  | «include» inner name args rest hv _ ih =>
    intro toks hwf ht
    obtain ⟨pre, fl, fr, post, rfl, hpre, hpost⟩ := tokTags_split_two toks [] inner rest (by simpa using ht)
    have hwpre := wf_append_left _ _ hwf
    have hwpost : WFToks post := wf_tail (wf_append_right pre _ hwf)
    have e : unlex (pre ++ .tag fl fr inner :: post) =
        unlex pre ++ (unlexTok (.tag fl fr inner) ++ unlex post) := by simp [unlex_append, unlex]
    rw [e]
    exact case_gen hwpre hpre
      (tagNode_of (by simp) ((node_INCLUDE _).mpr ⟨fl, fr, inner, name, args, rfl, hv⟩))
      (by simp [unlexTok]) (ih post hwpost hpost)
  | ifBlk oi p body ci rest ho _ hc _ ihb ihr =>
    intro toks hwf ht
    obtain ⟨pre, fl, fr, post1, rfl, hpre, hpost1⟩ :=
      tokTags_split_two toks [] oi (body ++ ci :: rest) (by simpa using ht)
    obtain ⟨mid, lc, rc, post, rfl, hmid, hpost⟩ := tokTags_split_two post1 body ci rest hpost1
    have hwpre := wf_append_left _ _ hwf
    have hw1 : WFToks (mid ++ .tag lc rc ci :: post) := wf_tail (wf_append_right pre _ hwf)
    have hwmid := wf_append_left _ _ hw1
    have hwpost : WFToks post := wf_tail (wf_append_right mid _ hw1)
    have e : unlex (pre ++ .tag fl fr oi :: (mid ++ .tag lc rc ci :: post)) =
        unlex pre ++ ((unlexTok (.tag fl fr oi) ++ (unlex mid ++ unlexTok (.tag lc rc ci))) ++ unlex post) := by
      simp [unlex_append, unlex, List.append_assoc]
    rw [e]
    exact case_gen hwpre hpre
      (tagNode_of (by simp) (if_block_match ((node_IF_OPEN _).mpr ⟨fl, fr, oi, p, rfl, ho⟩)
        (ihb mid hwmid hmid) ((node_IF_CLOSE _).mpr ⟨lc, rc, ci, rfl, hc⟩)))
      (by simp [unlexTok]) (ihr post hwpost hpost)
  | ifElse oi p b1 ei b2 ci rest ho _ he _ hc _ ih1 ih2 ihr =>
    intro toks hwf ht
    obtain ⟨pre, fl, fr, post1, rfl, hpre, hpost1⟩ :=
      tokTags_split_two toks [] oi (b1 ++ ei :: (b2 ++ ci :: rest)) (by simpa using ht)
    obtain ⟨mid1, le, re, post2, rfl, hmid1, hpost2⟩ :=
      tokTags_split_two post1 b1 ei (b2 ++ ci :: rest) hpost1
    obtain ⟨mid2, lc, rc, post, rfl, hmid2, hpost⟩ := tokTags_split_two post2 b2 ci rest hpost2
    have hwpre := wf_append_left _ _ hwf
    have hw1 : WFToks (mid1 ++ .tag le re ei :: (mid2 ++ .tag lc rc ci :: post)) :=
      wf_tail (wf_append_right pre _ hwf)
    have hwmid1 := wf_append_left _ _ hw1
    have hw2 : WFToks (mid2 ++ .tag lc rc ci :: post) :=
      wf_tail (wf_append_right mid1 _ hw1)
    have hwmid2 := wf_append_left _ _ hw2
    have hwpost : WFToks post := wf_tail (wf_append_right mid2 _ hw2)
    have e : unlex (pre ++ .tag fl fr oi :: (mid1 ++ .tag le re ei :: (mid2 ++ .tag lc rc ci :: post))) =
        unlex pre ++ ((unlexTok (.tag fl fr oi) ++ (unlex mid1 ++ ((unlexTok (.tag le re ei) ++ unlex mid2) ++
          unlexTok (.tag lc rc ci)))) ++ unlex post) := by
      simp [unlex_append, unlex, List.append_assoc]
    rw [e]
    exact case_gen hwpre hpre
      (tagNode_of (by simp) (if_else_match ((node_IF_OPEN _).mpr ⟨fl, fr, oi, p, rfl, ho⟩)
        (ih1 mid1 hwmid1 hmid1) ((node_ELSE_OPEN _).mpr ⟨le, re, ei, rfl, he⟩)
        (ih2 mid2 hwmid2 hmid2) ((node_IF_CLOSE _).mpr ⟨lc, rc, ci, rfl, hc⟩)))
      (by simp [unlexTok]) (ihr post hwpost hpost)
  | unlessBlk oi p body ci rest ho _ hc _ ihb ihr =>
    intro toks hwf ht
    obtain ⟨pre, fl, fr, post1, rfl, hpre, hpost1⟩ :=
      tokTags_split_two toks [] oi (body ++ ci :: rest) (by simpa using ht)
    obtain ⟨mid, lc, rc, post, rfl, hmid, hpost⟩ := tokTags_split_two post1 body ci rest hpost1
    have hwpre := wf_append_left _ _ hwf
    have hw1 : WFToks (mid ++ .tag lc rc ci :: post) := wf_tail (wf_append_right pre _ hwf)
    have hwmid := wf_append_left _ _ hw1
    have hwpost : WFToks post := wf_tail (wf_append_right mid _ hw1)
    have e : unlex (pre ++ .tag fl fr oi :: (mid ++ .tag lc rc ci :: post)) =
        unlex pre ++ ((unlexTok (.tag fl fr oi) ++ (unlex mid ++ unlexTok (.tag lc rc ci))) ++ unlex post) := by
      simp [unlex_append, unlex, List.append_assoc]
    rw [e]
    exact case_gen hwpre hpre
      (tagNode_of (by simp) (unless_block_match ((node_UNLESS_OPEN _).mpr ⟨fl, fr, oi, p, rfl, ho⟩)
        (ihb mid hwmid hmid) ((node_UNLESS_CLOSE _).mpr ⟨lc, rc, ci, rfl, hc⟩)))
      (by simp [unlexTok]) (ihr post hwpost hpost)
  | eachBlk oi p name body ci rest ho _ hc _ ihb ihr =>
    intro toks hwf ht
    obtain ⟨pre, fl, fr, post1, rfl, hpre, hpost1⟩ :=
      tokTags_split_two toks [] oi (body ++ ci :: rest) (by simpa using ht)
    obtain ⟨mid, lc, rc, post, rfl, hmid, hpost⟩ := tokTags_split_two post1 body ci rest hpost1
    have hwpre := wf_append_left _ _ hwf
    have hw1 : WFToks (mid ++ .tag lc rc ci :: post) := wf_tail (wf_append_right pre _ hwf)
    have hwmid := wf_append_left _ _ hw1
    have hwpost : WFToks post := wf_tail (wf_append_right mid _ hw1)
    have e : unlex (pre ++ .tag fl fr oi :: (mid ++ .tag lc rc ci :: post)) =
        unlex pre ++ ((unlexTok (.tag fl fr oi) ++ (unlex mid ++ unlexTok (.tag lc rc ci))) ++ unlex post) := by
      simp [unlex_append, unlex, List.append_assoc]
    rw [e]
    exact case_gen hwpre hpre
      (tagNode_of (by simp) (each_block_match ((node_EACH_OPEN _).mpr ⟨fl, fr, oi, p, name, rfl, ho⟩)
        (ihb mid hwmid hmid) ((node_EACH_CLOSE _).mpr ⟨lc, rc, ci, rfl, hc⟩)))
      (by simp [unlexTok]) (ihr post hwpost hpost)


theorem bnf_of_shape {src : String} {toks : List Tok} (hwf : WFToks toks) (hu : unlex toks = src.toList)
    (hN : NodesT TagShape (tokTags toks)) : BnfAccepts src := by
  have := nodes_of_nodesT_shape hN toks hwf rfl
  unfold BnfAccepts
  rw [matches_rule (n := "TEMPLATE") rfl]
  simp only [Bnf.a, Bnf.r, Bnf.s, Bnf.t]
  rw [← hu]
  exact this

/-- 文法の値が受理することは、字句規則に合うトークン列に分かれ、タグの並びが文法に合うことと同じ
（引数名の重複の禁止は除く）。 -/
theorem bnf_iff_shape (src : String) :
    BnfAccepts src ↔ ∃ toks, WFToks toks ∧ unlex toks = src.toList ∧ NodesT TagShape (tokTags toks) :=
  ⟨bnf_forward, fun ⟨toks, hwf, hu, hN⟩ => bnf_of_shape hwf hu hN⟩

/-! ### 引数名の重複の禁止 -/

/-- 並びのどの `include` も、引数名が重複しない。 -/
def NoDupTags (l : List (List Char)) : Prop :=
  ∀ x ∈ l, ∀ name args, IncludeShape x name args → (args.map Prod.fst).Nodup

theorem nodesT_strict {l : List (List Char)} (h : NodesT TagShape l) :
    NoDupTags l → NodesT TagGram l := by
  induction h with
  | nil => intro _; exact NodesT.nil
  | var inner p mo rest hv _ ih =>
    intro hnd
    exact NodesT.var inner p mo rest hv (ih fun x hx => hnd x (by simp [hx]))
  | unsecure inner p rest hv _ ih =>
    intro hnd
    exact NodesT.unsecure inner p rest hv (ih fun x hx => hnd x (by simp [hx]))
  | «include» inner name args rest hv _ ih =>
    intro hnd
    exact NodesT.include inner name args rest
      ((tagGram_include_iff _ _ _).mpr ⟨hv, hnd inner (by simp) name args hv⟩)
      (ih fun x hx => hnd x (by simp [hx]))
  | ifBlk oi p body ci rest ho _ hc _ ihb ihr =>
    intro hnd
    exact NodesT.ifBlk oi p body ci rest ho (ihb fun x hx => hnd x (by simp [hx])) hc
      (ihr fun x hx => hnd x (by simp [hx]))
  | ifElse oi p b1 ei b2 ci rest ho _ he _ hc _ ih1 ih2 ihr =>
    intro hnd
    exact NodesT.ifElse oi p b1 ei b2 ci rest ho (ih1 fun x hx => hnd x (by simp [hx])) he
      (ih2 fun x hx => hnd x (by simp [hx])) hc (ihr fun x hx => hnd x (by simp [hx]))
  | unlessBlk oi p body ci rest ho _ hc _ ihb ihr =>
    intro hnd
    exact NodesT.unlessBlk oi p body ci rest ho (ihb fun x hx => hnd x (by simp [hx])) hc
      (ihr fun x hx => hnd x (by simp [hx]))
  | eachBlk oi p name body ci rest ho _ hc _ ihb ihr =>
    intro hnd
    exact NodesT.eachBlk oi p name body ci rest ho (ihb fun x hx => hnd x (by simp [hx])) hc
      (ihr fun x hx => hnd x (by simp [hx]))

theorem nodesT_loose {l : List (List Char)} (h : NodesT TagGram l) :
    NodesT TagShape l := by
  induction h with
  | nil => exact NodesT.nil
  | var inner p mo rest hv _ ih => exact NodesT.var inner p mo rest hv ih
  | unsecure inner p rest hv _ ih => exact NodesT.unsecure inner p rest hv ih
  | «include» inner name args rest hv _ ih =>
    exact NodesT.include inner name args rest ((tagGram_include_iff _ _ _).mp hv).1 ih
  | ifBlk oi p body ci rest ho _ hc _ ihb ihr => exact NodesT.ifBlk oi p body ci rest ho ihb hc ihr
  | ifElse oi p b1 ei b2 ci rest ho _ he _ hc _ ih1 ih2 ihr =>
    exact NodesT.ifElse oi p b1 ei b2 ci rest ho ih1 he ih2 hc ihr
  | unlessBlk oi p body ci rest ho _ hc _ ihb ihr =>
    exact NodesT.unlessBlk oi p body ci rest ho ihb hc ihr
  | eachBlk oi p name body ci rest ho _ hc _ ihb ihr =>
    exact NodesT.eachBlk oi p name body ci rest ho ihb hc ihr

/-! ### 項目の列に戻す -/

theorem itemTags_split_two : ∀ (items : List Item) (a : List (List Char)) (x : List Char)
    (b : List (List Char)), tagsOf items = a ++ x :: b →
    ∃ i1 i2 : List Item, items = i1 ++ .tag x :: i2 ∧ tagsOf i1 = a ∧ tagsOf i2 = b
  | [], a, x, b, h => by simp [tagsOf] at h
  | .text s :: is, a, x, b, h => by
    have h' : tagsOf is = a ++ x :: b := by simpa [tagsOf] using h
    obtain ⟨i1, i2, rfl, h1, h2⟩ := itemTags_split_two is a x b h'
    exact ⟨.text s :: i1, i2, rfl, by simpa [tagsOf] using h1, h2⟩
  | .tag i :: is, a, x, b, h => by
    cases a with
    | nil =>
      simp [tagsOf] at h
      obtain ⟨rfl, h2⟩ := h
      exact ⟨[], is, rfl, rfl, by simpa [tagsOf] using h2⟩
    | cons y a' =>
      simp [tagsOf] at h
      obtain ⟨rfl, h2⟩ := h
      obtain ⟨i1, i2, rfl, h3, h4⟩ := itemTags_split_two is a' x b (by simpa [tagsOf] using h2)
      exact ⟨.tag i :: i1, i2, rfl, by rw [show tagsOf (Item.tag i :: i1) = i :: tagsOf i1 from rfl, h3], h4⟩

theorem derives_texts : ∀ items : List Item, tagsOf items = [] → ∃ nodes, Derives items nodes
  | [], _ => ⟨[], Derives.nil⟩
  | .text s :: is, h => by
    obtain ⟨ns, hd⟩ := derives_texts is (by simpa [tagsOf] using h)
    exact ⟨_, Derives.text s is ns hd⟩
  | .tag i :: is, h => by simp [tagsOf] at h

theorem derives_prefix : ∀ (i1 : List Item) (rest : List Item), tagsOf i1 = [] →
    (∃ nodes, Derives rest nodes) → ∃ nodes, Derives (i1 ++ rest) nodes
  | [], rest, _, h => by simpa using h
  | .text s :: is, rest, h1, h2 => by
    obtain ⟨ns, hd⟩ := derives_prefix is rest (by simpa [tagsOf] using h1) h2
    exact ⟨_, Derives.text s _ ns hd⟩
  | .tag i :: is, rest, h1, h2 => by simp [tagsOf] at h1

theorem derives_of_nodesT {l : List (List Char)} (h : NodesT TagGram l) :
    ∀ items : List Item, tagsOf items = l → ∃ nodes, Derives items nodes := by
  induction h with
  | nil => intro items hi; exact derives_texts items hi
  | var inner p mo rest hv _ ih =>
    intro items hi
    obtain ⟨i1, i2, rfl, h1, h2⟩ := itemTags_split_two items [] inner rest (by simpa using hi)
    obtain ⟨ns, hd⟩ := ih i2 h2
    exact derives_prefix i1 _ h1 ⟨_, Derives.var inner p mo i2 ns hv hd⟩
  | unsecure inner p rest hv _ ih =>
    intro items hi
    obtain ⟨i1, i2, rfl, h1, h2⟩ := itemTags_split_two items [] inner rest (by simpa using hi)
    obtain ⟨ns, hd⟩ := ih i2 h2
    exact derives_prefix i1 _ h1 ⟨_, Derives.unsecure inner p i2 ns hv hd⟩
  | «include» inner name args rest hv _ ih =>
    intro items hi
    obtain ⟨i1, i2, rfl, h1, h2⟩ := itemTags_split_two items [] inner rest (by simpa using hi)
    obtain ⟨ns, hd⟩ := ih i2 h2
    exact derives_prefix i1 _ h1 ⟨_, Derives.include inner name args i2 ns hv hd⟩
  | ifBlk oi p body ci rest ho _ hc _ ihb ihr =>
    intro items hi
    obtain ⟨i1, i2, rfl, h1, h2⟩ := itemTags_split_two items [] oi (body ++ ci :: rest) (by simpa using hi)
    obtain ⟨ib, ir, rfl, h3, h4⟩ := itemTags_split_two i2 body ci rest h2
    obtain ⟨nb, hb⟩ := ihb ib h3
    obtain ⟨ns, hr⟩ := ihr ir h4
    exact derives_prefix i1 _ h1 ⟨_, Derives.ifBlock oi ci p ib ir nb ns ho hb hc hr⟩
  | ifElse oi p b1 ei b2 ci rest ho _ he _ hc _ ih1 ih2 ihr =>
    intro items hi
    obtain ⟨i1, i2, rfl, h1, h2⟩ :=
      itemTags_split_two items [] oi (b1 ++ ei :: (b2 ++ ci :: rest)) (by simpa using hi)
    obtain ⟨ib1, ir1, rfl, h3, h4⟩ := itemTags_split_two i2 b1 ei (b2 ++ ci :: rest) h2
    obtain ⟨ib2, ir, rfl, h5, h6⟩ := itemTags_split_two ir1 b2 ci rest h4
    obtain ⟨n1, hb1⟩ := ih1 ib1 h3
    obtain ⟨n2, hb2⟩ := ih2 ib2 h5
    obtain ⟨ns, hr⟩ := ihr ir h6
    exact derives_prefix i1 _ h1 ⟨_, Derives.ifElse oi ei ci p ib1 ib2 ir n1 n2 ns ho hb1 he hb2 hc hr⟩
  | unlessBlk oi p body ci rest ho _ hc _ ihb ihr =>
    intro items hi
    obtain ⟨i1, i2, rfl, h1, h2⟩ := itemTags_split_two items [] oi (body ++ ci :: rest) (by simpa using hi)
    obtain ⟨ib, ir, rfl, h3, h4⟩ := itemTags_split_two i2 body ci rest h2
    obtain ⟨nb, hb⟩ := ihb ib h3
    obtain ⟨ns, hr⟩ := ihr ir h4
    exact derives_prefix i1 _ h1 ⟨_, Derives.unlessBlock oi ci p ib ir nb ns ho hb hc hr⟩
  | eachBlk oi p name body ci rest ho _ hc _ ihb ihr =>
    intro items hi
    obtain ⟨i1, i2, rfl, h1, h2⟩ := itemTags_split_two items [] oi (body ++ ci :: rest) (by simpa using hi)
    obtain ⟨ib, ir, rfl, h3, h4⟩ := itemTags_split_two i2 body ci rest h2
    obtain ⟨nb, hb⟩ := ihb ib h3
    obtain ⟨ns, hr⟩ := ihr ir h4
    exact derives_prefix i1 _ h1 ⟨_, Derives.eachBlock oi ci p name ib ir nb ns ho hb hc hr⟩

/-- トークン列が `NodesT TagGram` に合えば、字句規則と文法に合う（`Loads`）。 -/
theorem loads_of_nodesT {src : String} {toks : List Tok} (hwf : WFToks toks)
    (hu : unlex toks = src.toList) (hN : NodesT TagGram (tokTags toks)) : ∃ nodes, Loads src nodes := by
  have ht : tagsOf (trimSpec toks) = tokTags toks := by
    rw [← applyTrim_eq_trimSpec, applyTrim_tags]
  obtain ⟨nodes, hd⟩ := derives_of_nodesT hN (trimSpec toks) ht
  exact ⟨nodes, toks, trimSpec toks, hwf, hu, (trimRel_iff _ _).mpr rfl, hd⟩

/-- 字句規則に合うトークン列への分け方は、ただ 1 通り。 -/
theorem lx_unique {src : String} {a b : List Tok} (ha : WFToks a) (hua : unlex a = src.toList)
    (hb : WFToks b) (hub : unlex b = src.toList) : a = b := by
  have h1 := (tokenize_iff src a).mpr ⟨(wfToksI_iff a).mpr ha, hua⟩
  have h2 := (tokenize_iff src b).mpr ⟨(wfToksI_iff b).mpr hb, hub⟩
  rw [h1] at h2
  cases h2
  rfl

theorem mem_tokTags {toks : List Tok} {l r : Bool} {m : List Char} (h : Tok.tag l r m ∈ toks)
    (hc : m.head? ≠ some '%') : m ∈ tokTags toks := by
  unfold tokTags
  rw [List.mem_filterMap]
  exact ⟨.tag l r m, h, by simp [hc]⟩

theorem mem_tokTags_inv {toks : List Tok} {m : List Char} (h : m ∈ tokTags toks) :
    ∃ l r, Tok.tag l r m ∈ toks := by
  unfold tokTags at h
  rw [List.mem_filterMap] at h
  obtain ⟨a, ha, hfa⟩ := h
  cases a with
  | text s => simp at hfa
  | tag l r i =>
    by_cases hc : i.head? = some '%'
    · simp [hc] at hfa
    · simp [hc] at hfa; subst hfa; exact ⟨l, r, ha⟩

theorem noDupTags_of_distinct {src : String} {toks : List Tok} (hd : ArgsDistinct src)
    (hwf : WFToks toks) (hu : unlex toks = src.toList) : NoDupTags (tokTags toks) := by
  intro x hx name args hs
  obtain ⟨l, r, hm⟩ := mem_tokTags_inv hx
  exact hd toks hwf hu l r x hm name args hs

/-! ### `include` のタグの読み方 -/

theorem includeTail_eq (w1 nc ac w2 : List Char) (args : List (String × Path))
    (hw1 : IsWsPlus w1) (hn : NameGram nc) (ha : ArgsGram ac args) (hw2 : IsWsOpt w2) :
    includeTail (w1 ++ nc ++ ac ++ w2) =
      if (args.map Prod.fst).Nodup then some (.include (String.ofList nc) args) else none := by
  have hhead := argsGram_head ha w2 hw2
  obtain ⟨segs, hne, hnc, hid, hch⟩ := nameGram_segs hn
  have e : w1 ++ nc ++ ac ++ w2 = w1 ++ (nc ++ (ac ++ w2)) := by simp
  unfold includeTail
  rw [e, wsPlus_complete w1 _ hw1 (by
    intro y hy
    rw [hnc] at hy; simp at hy; subst hy; decide)]
  simp only [bind, Option.bind]
  rw [includeName_complete' nc _ hn (fun y hy => ws_not_idChar_or_slash y (hhead y hy))]
  simp only []
  rw [includeArgs_complete ha ((ac ++ w2).length + 1) w2 hw2 (by omega)]
  simp only []
  have : wsOpt w2 = [] := (wsOpt_eq_nil_iff _).mpr hw2
  by_cases hnd : (args.map Prod.fst).Nodup <;> simp [this, hnd]

theorem parseTag_include (r : List Char) (hr : ∀ y ∈ r.head?, isIdChar y = false) :
    parseTag ('!' :: ("include".toList ++ r)) = includeTail r := by
  have hw : word ("include".toList ++ r) = ("include".toList, r) :=
    word_complete "include".toList r (by decide) hr
  unfold parseTag
  simp only [hw]
  have h1 : ("include".toList = "unsecure".toList) = False := by decide
  simp [h1]

theorem includeShape_nodup {m : List Char} {name : String} {args : List (String × Path)}
    (hs : IncludeShape m name args) (hg : ∃ t, TagGram m t) : (args.map Prod.fst).Nodup := by
  obtain ⟨w1, nc, ac, w2, rfl, h1, h2, h3, h4, rfl⟩ := hs
  obtain ⟨t, ht⟩ := hg
  have hp := parseTag_complete ht
  have hr : ∀ y ∈ (w1 ++ nc ++ ac ++ w2).head?, isIdChar y = false := by
    intro y hy
    obtain ⟨hne, hall⟩ := h1
    cases w1 with
    | nil => exact absurd rfl hne
    | cons c w1' =>
      simp at hy; subst hy
      have := hall c (by simp)
      simp [isWs] at this
      rcases this with ((h | h) | h) | h <;> subst h <;> decide
  have e : '!' :: "include".toList ++ w1 ++ nc ++ ac ++ w2 =
      '!' :: ("include".toList ++ (w1 ++ nc ++ ac ++ w2)) := by simp
  rw [e, parseTag_include _ hr, includeTail_eq w1 nc ac w2 args h1 h2 h3 h4] at hp
  by_cases hnd : (args.map Prod.fst).Nodup
  · exact hnd
  · simp [hnd] at hp

theorem nodesT_mem_gram {l : List (List Char)} (h : NodesT TagGram l) :
    ∀ x ∈ l, ∃ t, TagGram x t := by
  induction h with
  | nil => intro x hx; simp at hx
  | var inner p mo rest hv _ ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨_, hv⟩
    · exact ih x hx
  | unsecure inner p rest hv _ ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨_, hv⟩
    · exact ih x hx
  | «include» inner name args rest hv _ ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨_, hv⟩
    · exact ih x hx
  | ifBlk oi p body ci rest ho _ hc _ ihb ihr =>
    intro x hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | rfl | hx
    · exact ⟨_, ho⟩
    · exact ihb x hx
    · exact ⟨_, hc⟩
    · exact ihr x hx
  | ifElse oi p b1 ei b2 ci rest ho _ he _ hc _ ih1 ih2 ihr =>
    intro x hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | rfl | hx | rfl | hx
    · exact ⟨_, ho⟩
    · exact ih1 x hx
    · exact ⟨_, he⟩
    · exact ih2 x hx
    · exact ⟨_, hc⟩
    · exact ihr x hx
  | unlessBlk oi p body ci rest ho _ hc _ ihb ihr =>
    intro x hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | rfl | hx
    · exact ⟨_, ho⟩
    · exact ihb x hx
    · exact ⟨_, hc⟩
    · exact ihr x hx
  | eachBlk oi p name body ci rest ho _ hc _ ihb ihr =>
    intro x hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | rfl | hx
    · exact ⟨_, ho⟩
    · exact ihb x hx
    · exact ⟨_, hc⟩
    · exact ihr x hx

theorem loads_argsDistinct {src : String} (h : ∃ nodes, Loads src nodes) : ArgsDistinct src := by
  obtain ⟨nodes, toks0, items, hwf0, hu0, htrim, hd⟩ := h
  intro toks hwf hu l r m hm name args hs
  have := lx_unique hwf hu hwf0 hu0
  subst this
  have ht : tokTags toks = tagsOf items := by
    rw [(trimRel_iff _ _).mp htrim, ← applyTrim_eq_trimSpec, applyTrim_tags]
  have hmem : m ∈ tokTags toks := by
    refine mem_tokTags hm ?_
    obtain ⟨w1, nc, ac, w2, rfl, _⟩ := hs
    simp
  rw [ht] at hmem
  exact includeShape_nodup hs (nodesT_mem_gram (nodesT_of_derives hd) m hmem)

/-- 文法の値（`bnf.md` の文法ブロック）に合い、`include` の引数名が重複しなければ、字句規則と文法に合う。 -/
theorem loads_of_bnf {src : String} (hb : BnfAccepts src) (hd : ArgsDistinct src) :
    ∃ nodes, Loads src nodes := by
  obtain ⟨toks, hwf, hu, hN⟩ := bnf_forward hb
  exact loads_of_nodesT hwf hu (nodesT_strict hN (noDupTags_of_distinct hd hwf hu))

/-- `bnf.md` の文法ブロックと文法の外の制約（`BnfValid`）は、字句規則と文法（`Spec/`）に合う入力と、
ちょうど一致する。 -/
theorem bnf_valid_iff (src : String) : BnfValid src ↔ ∃ nodes, Loads src nodes := by
  constructor
  · rintro ⟨hb, hd⟩
    exact loads_of_bnf hb hd
  · intro h
    obtain ⟨nodes, hl⟩ := h
    exact ⟨bnf_of_loads hl, loads_argsDistinct ⟨nodes, hl⟩⟩

end Natsuzora
