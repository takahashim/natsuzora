import Natsuzora.LexGrammar
import Natsuzora.Proofs

/-! 字句解析と字句の文法の一致（`spec/formal.md` の段階 6）。

結論は最後の `tokenize_iff`：実装の `tokenize` が成功するのは、字句規則に合うトークン列
（`LexGrammar.lean` の `WFToksF`）を元の文字列に戻したものに限るときで、ちょうどそのときである。
前半はテキストの書き出し `encText` の補題、後半は字句解析の健全性（`lex_sound`）と完全性（`lex_complete`）。
主張だけを追えば、`tokenize_iff` の意味が分かる。 -/

namespace Natsuzora

/-! ### `encText` -/

theorem encText_cons_ne (x : Char) (l : List Char) (h : ¬(x = '{' ∧ l.head? = some '[')) :
    encText (x :: l) = x :: encText l := by
  apply encText.eq_2
  intro r hx hl
  exact h ⟨hx, by simp [hl]⟩

theorem encText_esc (r : List Char) :
    encText ('{' :: '[' :: r) = '{' :: '[' :: '{' :: ']' :: '}' :: encText r :=
  encText.eq_1 r

theorem encText_append' (b : List Char) : ∀ (n : Nat) (a : List Char), a.length ≤ n →
    ¬(a.getLast? = some '{' ∧ b.head? = some '[') → encText (a ++ b) = encText a ++ encText b := by
  intro n
  induction n with
  | zero =>
    intro a ha _
    have : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [encText.eq_3]
  | succ n ih =>
    intro a ha h
    cases a with
    | nil => simp [encText.eq_3]
    | cons x t =>
      cases t with
      | nil =>
        have : ¬(x = '{' ∧ b.head? = some '[') := fun e => h ⟨by simp [e.1], e.2⟩
        simp only [List.cons_append, List.nil_append]
        rw [encText_cons_ne x b this, encText_cons_ne x [] (by simp), encText.eq_3]
        simp
      | cons y t' =>
        by_cases hp : x = '{' ∧ y = '['
        · obtain ⟨rfl, rfl⟩ := hp
          have h' : ¬(t'.getLast? = some '{' ∧ b.head? = some '[') := by
            intro e
            apply h
            refine ⟨?_, e.2⟩
            cases t' with
            | nil => simp at e
            | cons z u => simpa [List.getLast?_cons_cons] using e.1
          simp only [List.cons_append]
          rw [encText_esc, encText_esc, ih t' (by simp at ha; omega) h']
          simp
        · have hx : ¬(x = '{' ∧ (y :: t' ++ b).head? = some '[') := by
            rintro ⟨h1, h2⟩
            exact hp ⟨h1, by simpa using h2⟩
          have hx' : ¬(x = '{' ∧ (y :: t').head? = some '[') := by
            rintro ⟨h1, h2⟩
            exact hp ⟨h1, by simpa using h2⟩
          have h' : ¬((y :: t').getLast? = some '{' ∧ b.head? = some '[') := by
            intro e
            apply h
            refine ⟨?_, e.2⟩
            simpa [List.getLast?_cons_cons] using e.1
          have e1 : x :: y :: t' ++ b = x :: (y :: t' ++ b) := rfl
          rw [e1, encText_cons_ne x _ hx, ih (y :: t') (by simp at ha ⊢; omega) h',
            encText_cons_ne x _ hx']
          simp

theorem encText_append (a b : List Char) (h : ¬(a.getLast? = some '{' ∧ b.head? = some '[')) :
    encText (a ++ b) = encText a ++ encText b :=
  encText_append' b a.length a (Nat.le_refl _) h

/-! ### トークン列 -/

theorem unlex_append (a b : List Tok) : unlex (a ++ b) = unlex a ++ unlex b := by
  simp [unlex]

theorem dropLast_append_last : ∀ (l : List Char) (d : Char), l.getLast? = some d →
    l.dropLast ++ [d] = l
  | [], d, h => by simp at h
  | [x], d, h => by simp at h; simp [h]
  | x :: y :: t, d, h => by
    have h' : (y :: t).getLast? = some d := by simpa [List.getLast?_cons_cons] using h
    have := dropLast_append_last (y :: t) d h'
    simp [List.dropLast_cons_cons, this]

theorem splitTrim_tagBody (body : List Char) (l r : Bool) (inner : List Char)
    (h : splitTrim body = (l, r, inner)) : tagBody l r inner = body := by
  unfold splitTrim at h
  split at h
  rename_i x l0 b1 heq
  have hfirst : (l0 = true ∧ body = '-' :: b1) ∨ (l0 = false ∧ b1 = body) := by
    split at heq
    · rename_i t
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact Or.inl ⟨rfl, rfl⟩
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact Or.inr ⟨rfl, rfl⟩
  split at h
  · rename_i hl
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have := dropLast_append_last b1 '-' hl
    rcases hfirst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [tagBody, this]
    · simpa [tagBody] using this
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rcases hfirst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [tagBody]
    · simp [tagBody]

theorem WFToks_snoc : ∀ (ts : List Tok) (t : Tok), WFToksF ts → TokOkF t →
    (∀ x ∈ ts.getLast?, ¬(x.isText = true ∧ t.isText = true)) → WFToksF (ts ++ [t])
  | [], t, _, ht, _ => by simpa [WFToksF] using ht
  | [a], t, ha, ht, hl => by
    refine ⟨?_, hl a (by simp), ?_⟩
    · simpa [WFToksF] using ha
    · simpa [WFToksF] using ht
  | a :: b :: r, t, h, ht, hl => by
    obtain ⟨h1, h2, h3⟩ := h
    have := WFToks_snoc (b :: r) t h3 ht (by simpa [List.getLast?_cons_cons] using hl)
    exact ⟨h1, h2, by simpa using this⟩

theorem flush_ok (acc : List Char) (out : List Tok) (hwf : WFToksF out.reverse)
    (hhead : ∀ h ∈ out.head?, h.isText = false) :
    WFToksF (flush acc out).reverse ∧
    unlex (flush acc out).reverse = unlex out.reverse ++ encText acc.reverse := by
  by_cases he : acc.isEmpty = true
  · have : acc = [] := List.isEmpty_iff.mp he
    subst this
    simp only [flush, he, ite_true]
    exact ⟨hwf, by simp [encText]⟩
  · have hne : acc ≠ [] := fun e => he (by simp [e])
    simp only [flush, he, ite_false, Bool.false_eq_true, List.reverse_cons]
    refine ⟨?_, ?_⟩
    · apply WFToks_snoc _ _ hwf
      · simpa [TokOkF] using hne
      · intro x hx
        have : x ∈ out.head? := by simpa [List.getLast?_reverse] using hx
        have := hhead x this
        simp [this]
    · rw [unlex_append]
      simp [unlex, unlexTok]

theorem lex_sound : ∀ (n : Nat) (cs acc : List Char) (out : List Tok) (toks : List Tok),
    cs.length < n → (acc.head? = some '{' → cs.head? ≠ some '[') → WFToksF out.reverse →
    (∀ h ∈ out.head?, h.isText = false) → lex n cs acc out = .ok toks →
    WFToksF toks ∧ unlex toks = unlex out.reverse ++ encText acc.reverse ++ cs := by
  intro n
  induction n with
  | zero => intro cs acc out toks h; omega
  | succ n ih =>
    intro cs acc out toks hlen hacc hwf hhead h
    unfold lex at h
    split at h
    · -- 入力の終わり
      simp only [LexResult.ok.injEq] at h
      subst h
      by_cases he : acc.isEmpty = true
      · have : acc = [] := List.isEmpty_iff.mp he
        subst this
        simp only [flush, he, ite_true]
        exact ⟨hwf, by simp [encText]⟩
      · have hne : acc ≠ [] := fun e => he (by simp [e])
        simp only [flush, he, ite_false, Bool.false_eq_true, List.reverse_cons]
        refine ⟨?_, ?_⟩
        · apply WFToks_snoc _ _ hwf
          · simpa [TokOkF] using hne
          · intro x hx
            have : x ∈ out.head? := by simpa [List.getLast?_reverse] using hx
            have := hhead x this
            simp [this]
        · rw [unlex_append]
          simp [unlex, unlexTok]
    · -- デリミタエスケープ
      rename_i rest
      obtain ⟨hw, hu⟩ := ih rest ('[' :: '{' :: acc) out toks (by simp at hlen; omega) (by simp)
        hwf hhead h
      refine ⟨hw, ?_⟩
      rw [hu]
      have : encText (('[' :: '{' :: acc).reverse) = encText acc.reverse ++
          ['{', '[', '{', ']', '}'] := by
        have e : ('[' :: '{' :: acc).reverse = acc.reverse ++ ['{', '['] := by simp
        rw [e, encText_append acc.reverse ['{', '['] (by simp)]
        have := encText_esc []
        simpa [encText.eq_3] using this
      rw [this]
      simp
    · -- タグ
      rename_i rest hne
      cases hs : scanTag rest [] with
      | none => rw [hs] at h; simp at h
      | some r =>
        obtain ⟨body, rest'⟩ := r
        rw [hs] at h
        dsimp only at h
        obtain ⟨hF, hFu⟩ := flush_ok acc out hwf hhead
        cases hst : splitTrim body with
        | mk l rr =>
          obtain ⟨r2, inner⟩ := rr
          rw [hst] at h
          simp only [] at h
          obtain ⟨b, hb, hrest, hmin⟩ := scanTag_first_close rest [] body rest' hs
          simp only [List.reverse_nil, List.nil_append] at hb
          subst hb
          have hbody := splitTrim_tagBody body l r2 inner hst
          have hnc : NoClose (tagBody l r2 inner) := by
            rw [hbody]
            intro p q hpq
            have := hmin p (q ++ ']' :: '}' :: rest') (by rw [hrest, hpq]; simp)
            rw [hpq] at this
            simp only [List.length_append, List.length_cons] at this
            omega
          have hnb : tagBody l r2 inner ≠ ['{'] := by
            rw [hbody]
            intro e
            apply hne rest'
            rw [hrest, e]
            rfl
          have htok : TokOkF (.tag l r2 inner) := ⟨hnc, by rw [hbody]; exact hst, hnb⟩
          have hlen' : rest'.length < n := by
            have := scanTag_rest_shorter rest [] body rest' hs
            simp at hlen; omega
          have hwf' : WFToksF (Tok.tag l r2 inner :: flush acc out).reverse := by
            rw [List.reverse_cons]
            exact WFToks_snoc _ _ hF htok (by intro x _ hx; simp [Tok.isText] at hx)
          obtain ⟨hw, hu⟩ := ih rest' [] (Tok.tag l r2 inner :: flush acc out) toks hlen' (by simp)
            hwf' (by intro x hx; simp at hx; subst hx; rfl) h
          refine ⟨hw, ?_⟩
          rw [hu, List.reverse_cons, unlex_append, hFu]
          have : unlex [Tok.tag l r2 inner] = '{' :: '[' :: (body ++ [']', '}']) := by
            simp [unlex, unlexTok, hbody]
          rw [this, hrest]
          simp [encText.eq_3]
    · -- 普通の文字
      rename_i c rest hn1 hn2
      have hc : (c :: acc).head? = some '{' → rest.head? ≠ some '[' := by
        intro hh
        have : c = '{' := by simpa using hh
        subst this
        intro e
        cases rest with
        | nil => simp at e
        | cons y t =>
          simp at e; subst e
          exact hn2 t rfl rfl
      obtain ⟨hw, hu⟩ := ih rest (c :: acc) out toks (by simp at hlen; omega) hc hwf hhead h
      refine ⟨hw, ?_⟩
      rw [hu]
      have : encText ((c :: acc).reverse) = encText acc.reverse ++ [c] := by
        have e : (c :: acc).reverse = acc.reverse ++ [c] := by simp
        rw [e, encText_append acc.reverse [c] (by
          intro ⟨h1, h2⟩
          have : acc.head? = some '{' := by simpa [List.getLast?_reverse] using h1
          have := hacc this
          simp at h2; subst h2
          simp at this),
          encText_cons_ne c [] (by simp), encText.eq_3]
      rw [this]
      simp

theorem tokenize_sound (src : String) (toks : List Tok) (h : tokenize src = .ok toks) :
    WFToksF toks ∧ unlex toks = src.toList := by
  unfold tokenize at h
  have := lex_sound (src.toList.length + 1) src.toList [] [] toks (by omega) (by simp)
    (by simp [WFToksF]) (by simp) h
  simpa [unlex, encText.eq_3] using this

/-! ### 完全性：字句の文法に合うトークン列は、字句解析で元に戻る -/

theorem lex_plain (c : Char) (X acc : List Char) (out : List Tok) (n : Nat)
    (h : ¬(c = '{' ∧ X.head? = some '[')) :
    lex (n + 1) (c :: X) acc out = lex n X (c :: acc) out := by
  conv => lhs; unfold lex
  split
  · rename_i heq; simp at heq
  · rename_i r heq
    simp at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact absurd ⟨rfl, rfl⟩ h
  · rename_i rest _ heq
    simp at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact absurd ⟨rfl, rfl⟩ h
  · rename_i heq
    have := List.cons.inj heq
    obtain ⟨rfl, rfl⟩ := this
    rfl

theorem lex_escape (r acc : List Char) (out : List Tok) (n : Nat) :
    lex (n + 1) ('{' :: '[' :: '{' :: ']' :: '}' :: r) acc out = lex n r ('[' :: '{' :: acc) out := by
  simp [lex]

theorem encText_head (x : Char) (t : List Char) : (encText (x :: t)).head? = some x := by
  by_cases h : x = '{' ∧ t.head? = some '['
  · obtain ⟨rfl, h2⟩ := h
    cases t with
    | nil => simp at h2
    | cons y t' =>
      simp at h2; subst h2
      rw [encText_esc]; rfl
  · rw [encText_cons_ne x t h]; rfl

theorem lex_text : ∀ (k : Nat) (s : List Char), s.length ≤ k → ∀ (rest acc : List Char)
    (out : List Tok) (n m : Nat), rest.head? ≠ some '[' → (encText s ++ rest).length < n →
    rest.length < m → lex n (encText s ++ rest) acc out = lex m rest (s.reverse ++ acc) out := by
  intro k
  induction k with
  | zero =>
    intro s hs rest acc out n m hr hn hm
    have : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simpa [encText.eq_3] using lex_fuel_stable n m rest acc out (by simpa [encText.eq_3] using hn) hm
  | succ k ih =>
    intro s hs rest acc out n m hr hn hm
    cases s with
    | nil =>
      simpa [encText.eq_3] using lex_fuel_stable n m rest acc out (by simpa [encText.eq_3] using hn) hm
    | cons c s' =>
      by_cases hesc : c = '{' ∧ s'.head? = some '['
      · obtain ⟨rfl, h2⟩ := hesc
        cases s' with
        | nil => simp at h2
        | cons y s'' =>
          simp at h2; subst h2
          rw [encText_esc] at hn ⊢
          cases n with
          | zero => simp at hn
          | succ n' =>
            rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append,
              List.cons_append, lex_escape]
            have := ih s'' (by simp at hs; omega) rest ('[' :: '{' :: acc) out n' m hr
              (by simp only [List.length_append, List.length_cons] at hn ⊢; omega) hm
            rw [this]
            simp
      · have hnext : ¬(c = '{' ∧ (encText s' ++ rest).head? = some '[') := by
          rintro ⟨h1, h2⟩
          apply hesc
          refine ⟨h1, ?_⟩
          cases s' with
          | nil => simp [encText.eq_3] at h2; exact absurd h2 hr
          | cons y t =>
            have hy := encText_head y t
            cases hE : encText (y :: t) with
            | nil => rw [hE] at hy; simp at hy
            | cons z zs =>
              rw [hE] at hy h2
              simp at hy h2
              simp [← hy, h2]
        rw [encText_cons_ne c s' (by simpa using hesc)] at hn ⊢
        cases n with
        | zero => simp at hn
        | succ n' =>
          rw [List.cons_append, lex_plain c _ acc out n' hnext]
          have := ih s' (by simp at hs; omega) rest (c :: acc) out n' m hr
            (by simp only [List.length_append, List.length_cons] at hn ⊢; omega) hm
          rw [this]
          simp

theorem scanTag_of_noclose (rest : List Char) : ∀ (body acc : List Char), NoClose body →
    scanTag (body ++ ']' :: '}' :: rest) acc = some (acc.reverse ++ body, rest)
  | [], acc, _ => by simpa using scanTag_close rest acc
  | c :: t, acc, h => by
    have hne : ¬(c = ']' ∧ ∃ r, t ++ ']' :: '}' :: rest = '}' :: r) := by
      rintro ⟨rfl, r, hr⟩
      cases t with
      | nil => simp at hr
      | cons d t' =>
        simp at hr
        obtain ⟨rfl, _⟩ := hr
        exact h [] t' (by simp)
    have h' : NoClose t := fun p q hpq => h (c :: p) q (by simp [hpq])
    rw [List.cons_append, scanTag_step c _ acc hne, scanTag_of_noclose rest t (c :: acc) h']
    simp

theorem not_escape_of_tag (body rest r : List Char) (hnc : NoClose body) (hnb : body ≠ ['{'])
    (h : body ++ ']' :: '}' :: rest = '{' :: ']' :: '}' :: r) : False := by
  cases body with
  | nil => simp at h
  | cons d b =>
    simp at h
    obtain ⟨rfl, h2⟩ := h
    cases b with
    | nil => exact hnb rfl
    | cons e b' =>
      simp at h2
      obtain ⟨rfl, h3⟩ := h2
      cases b' with
      | nil => simp at h3
      | cons f b'' =>
        simp at h3
        obtain ⟨rfl, _⟩ := h3
        exact hnc ['{'] b'' (by simp)

theorem lex_tag_step (l r : Bool) (inner rest acc : List Char) (out : List Tok) (n : Nat)
    (h : TokOkF (.tag l r inner)) :
    lex (n + 1) ('{' :: '[' :: (tagBody l r inner ++ ']' :: '}' :: rest)) acc out =
      lex n rest [] (.tag l r inner :: flush acc out) := by
  obtain ⟨hnc, hst, hnb⟩ := h
  conv => lhs; unfold lex
  split
  · rename_i heq; simp at heq
  · rename_i r' heq
    simp at heq
    exact (not_escape_of_tag _ rest r' hnc hnb heq).elim
  · rename_i rest' _ heq
    have hr' : rest' = tagBody l r inner ++ ']' :: '}' :: rest :=
      ((List.cons.inj (List.cons.inj heq).2).2).symm
    subst hr'
    rw [scanTag_of_noclose rest _ [] hnc]
    simp only [List.reverse_nil, List.nil_append]
    rw [hst]
  · rename_i c rest' hx1 hx2 heq
    obtain ⟨rfl, hc⟩ := List.cons.inj heq
    exact (hx2 (tagBody l r inner ++ ']' :: '}' :: rest) rfl hc.symm).elim

theorem WFToks_cons {t : Tok} {ts : List Tok} (h : WFToksF (t :: ts)) :
    TokOkF t ∧ WFToksF ts ∧ ∀ t2 ∈ ts.head?, ¬(t.isText = true ∧ t2.isText = true) := by
  cases ts with
  | nil => exact ⟨h, by simp [WFToksF], by simp⟩
  | cons t2 ts' =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h3, by intro x hx; simp at hx; subst hx; exact h2⟩

theorem unlex_cons (t : Tok) (ts : List Tok) : unlex (t :: ts) = unlexTok t ++ unlex ts := by
  simp [unlex]

theorem lex_complete : ∀ (toks : List Tok), WFToksF toks → ∀ (acc : List Char) (out : List Tok)
    (n : Nat), (unlex toks).length < n →
    (acc ≠ [] → ∀ t ∈ toks.head?, t.isText = false) →
    (acc.head? = some '{' → (unlex toks).head? ≠ some '[') →
    lex n (unlex toks) acc out = .ok ((flush acc out).reverse ++ toks) := by
  intro toks
  induction toks with
  | nil =>
    intro _ acc out n hn _ _
    cases n with
    | zero => simp [unlex] at hn
    | succ n => simp [unlex, lex]
  | cons t ts ih =>
    intro hwf acc out n hn hacc hhead
    obtain ⟨hok, hts, hadj⟩ := WFToks_cons hwf
    cases t with
    | text s =>
      have hacc0 : acc = [] := by
        cases hc : acc with
        | nil => rfl
        | cons x r =>
          have := hacc (by simp [hc]) (Tok.text s) (by simp)
          simp [Tok.isText] at this
      subst hacc0
      have hnext : (unlex ts).head? ≠ some '[' := by
        cases ts with
        | nil => simp [unlex]
        | cons t2 ts' =>
          cases t2 with
          | text s2 => exact absurd ⟨rfl, rfl⟩ (hadj (Tok.text s2) (by simp))
          | tag l r inner => simp [unlex_cons, unlexTok]
      have hs : s.toList ≠ [] := hok
      rw [unlex_cons] at hn ⊢
      simp only [unlexTok] at hn ⊢
      rw [lex_text s.toList.length s.toList (Nat.le_refl _) (unlex ts) [] out n ((unlex ts).length + 1)
        hnext hn (by omega)]
      rw [ih hts (s.toList.reverse ++ []) out ((unlex ts).length + 1) (by omega)
        (by
          intro _ t2 ht2
          cases ts with
          | nil => simp at ht2
          | cons t3 ts' =>
            simp at ht2; subst ht2
            cases t3 with
            | text s3 => exact absurd ⟨rfl, rfl⟩ (hadj (Tok.text s3) (by simp))
            | tag => rfl)
        (by intro _; exact hnext)]
      have : s.toList.reverse ++ [] ≠ [] := by simpa using hs
      have hs2 : s ≠ "" := by
        intro e; apply hs; simp [e]
      simp [flush, hs2]
    | tag l r inner =>
      cases n with
      | zero => simp [unlex_cons] at hn
      | succ n =>
        rw [unlex_cons]
        simp only [unlexTok, List.cons_append]
        have e : tagBody l r inner ++ [']', '}'] ++ unlex ts =
            tagBody l r inner ++ ']' :: '}' :: unlex ts := by simp
        rw [e, lex_tag_step l r inner (unlex ts) acc out n hok]
        rw [ih hts [] (Tok.tag l r inner :: flush acc out) n (by
          simp [unlex_cons, unlexTok] at hn; omega) (by simp) (by simp)]
        simp [flush]

theorem tokenize_complete (toks : List Tok) (h : WFToksF toks) :
    tokenize (String.ofList (unlex toks)) = .ok toks := by
  unfold tokenize
  rw [String.toList_ofList]
  have := lex_complete toks h [] [] ((unlex toks).length + 1) (by omega) (by simp) (by simp)
  simpa [flush] using this

/-- 字句解析が成功する入力は、字句規則に合うトークン列を元の文字列に戻したものに限り、
トークン列は、文字列から一意に決まる。 -/
theorem tokenize_iff (src : String) (toks : List Tok) :
    tokenize src = .ok toks ↔ WFToksF toks ∧ unlex toks = src.toList := by
  constructor
  · exact tokenize_sound src toks
  · rintro ⟨hw, hu⟩
    have := tokenize_complete toks hw
    rw [hu, String.ofList_toList] at this
    exact this

end Natsuzora
