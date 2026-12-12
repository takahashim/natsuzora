import Natsuzora.Contract.Lex
import Natsuzora.Spec.ContractLex

/-! 字句解析（`Contract/Lex.lean`）が、字句規則（`Spec/ContractLex.lean`）と一致する：`lex cs = some ts ↔ Lexes cs ts`。

結論は `lex_iff`。文字の分類の一致から始め、`lexGo` の健全性と完全性を示す。
燃料 `n` が入力の長さ以上あれば結果は燃料によらない、という形で書く。 -/

namespace Natsuzora.Contract

theorem isUpper_iff (c : Char) : isUpper c = true ↔ IsUpper c := by
  simp [isUpper, IsUpper]

theorem isLower_iff (c : Char) : isLower c = true ↔ IsLower c := by
  simp [isLower, IsLower]

theorem isIdChar_iff (c : Char) : isIdChar c = true ↔ IsIdChar c := by
  simp only [isIdChar, IsIdChar, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, isUpper_iff, isLower_iff,
    decide_eq_true_eq, or_assoc]

theorem isIdChar_false (d : Char) (h : ¬ IsIdChar d) : isIdChar d = false := by
  cases hb : isIdChar d with
  | false => rfl
  | true => exact absurd ((isIdChar_iff d).mp hb) h

theorem map_cons_some {x : Option (List Tok)} {ts : List Tok} {t : Tok} (h : (t :: ·) <$> x = some ts) :
    ∃ r, x = some r ∧ ts = t :: r := by
  cases x with
  | none => simp at h
  | some r => simp at h; exact ⟨r, rfl, h.symm⟩

theorem take_mem (p : Char → Bool) : ∀ (cs : List Char), ∀ d ∈ cs.takeWhile p, p d = true := by
  intro cs
  induction cs with
  | nil => simp
  | cons a as ih =>
    intro d hd
    by_cases h : p a = true
    · simp [h] at hd
      rcases hd with rfl | hd
      · exact h
      · exact ih d hd
    · simp [h] at hd

theorem drop_head (p : Char → Bool) : ∀ (cs : List Char), ∀ d r, cs.dropWhile p = d :: r → p d = false := by
  intro cs
  induction cs with
  | nil => simp
  | cons a as ih =>
    intro d r hd
    by_cases h : p a = true
    · simp [h] at hd
      exact ih d r hd
    · simp [h] at hd
      obtain ⟨rfl, _⟩ := hd
      simpa using h

theorem take_drop_append (p : Char → Bool) (w rest : List Char) (h1 : ∀ d ∈ w, p d = true)
    (h2 : ∀ d r, rest = d :: r → p d = false) :
    (w ++ rest).takeWhile p = w ∧ (w ++ rest).dropWhile p = rest := by
  induction w with
  | nil =>
    cases rest with
    | nil => simp
    | cons d r => simp [h2 d r rfl]
  | cons a w ih =>
    have ha := h1 a (by simp)
    obtain ⟨i1, i2⟩ := ih (fun d hd => h1 d (by simp [hd]))
    simp [ha, i1, i2]

theorem dropWhile_head (cs : List Char) :
    (cs.dropWhile (· != '\n')) = [] ∨ ∃ r, cs.dropWhile (· != '\n') = '\n' :: r := by
  cases h : cs.dropWhile (· != '\n') with
  | nil => exact .inl rfl
  | cons d r =>
    right
    have := drop_head (· != '\n') cs d r h
    simp at this
    exact ⟨r, by rw [this]⟩

theorem takeWhile_mem (cs : List Char) : ∀ c ∈ cs.takeWhile (· != '\n'), c ≠ '\n' := by
  intro c hc
  have := take_mem (· != '\n') cs c hc
  simpa using this

theorem takeWhile_dropWhile (cs : List Char) : cs.takeWhile (· != '\n') ++ cs.dropWhile (· != '\n') = cs :=
  List.takeWhile_append_dropWhile


set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem lower_bounds (c : Char) (h : IsLower c) : 97 ≤ c.toNat ∧ c.toNat ≤ 122 := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨UInt32.le_iff_toNat_le.mp (Char.le_def.mp h1), UInt32.le_iff_toNat_le.mp (Char.le_def.mp h2)⟩

theorem upper_bounds (c : Char) (h : IsUpper c) : 65 ≤ c.toNat ∧ c.toNat ≤ 90 := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨UInt32.le_iff_toNat_le.mp (Char.le_def.mp h1), UInt32.le_iff_toNat_le.mp (Char.le_def.mp h2)⟩

theorem beq_false_of (c x : Char) (h : c.toNat ≠ x.toNat) : (c == x) = false := by
  simpa using fun e => h (by rw [e])

/-- 英字の先頭文字は、空白、改行、記号のどれでもない：トークンの分岐の前の条件が、すべて偽になる。 -/
theorem alpha_dispatch (c : Char)
    (hb : (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122)) :
    ((c == ' ' || c == '\t' || c == '\r') = true → False) ∧ ((c == '\n') = true → False) ∧
    ((c == '#') = true → False) ∧ ((c == ':') = true → False) ∧ ((c == '{') = true → False) ∧
    ((c == '}') = true → False) ∧ ((c == '[') = true → False) ∧ ((c == ']') = true → False) ∧
    ((c == '?') = true → False) ∧ ((c == '!') = true → False) ∧ ((c == '+') = true → False) ∧
    ((c == '*') = true → False) ∧ ((c == '-') = true → False) := by
  have nb : ∀ x : Char, (x.toNat < 65 ∨ x.toNat = 91 ∨ x.toNat = 93 ∨ x.toNat = 123 ∨ x.toNat = 125) →
      (c == x) = false := by
    intro x hx
    apply beq_false_of
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · simp [nb ' ' (by decide), nb '\t' (by decide), nb '\r' (by decide)] at h
  · simp [nb '\n' (by decide)] at h
  · simp [nb '#' (by decide)] at h
  · simp [nb ':' (by decide)] at h
  · simp [nb '{' (by decide)] at h
  · simp [nb '}' (by decide)] at h
  · simp [nb '[' (by decide)] at h
  · simp [nb ']' (by decide)] at h
  · simp [nb '?' (by decide)] at h
  · simp [nb '!' (by decide)] at h
  · simp [nb '+' (by decide)] at h
  · simp [nb '*' (by decide)] at h
  · simp [nb '-' (by decide)] at h


theorem punct_dispatch (c : Char) (t : Tok) (hp : Punct c t) (n : Nat) (cs : List Char) :
    lexGo (n + 1) (c :: cs) = (t :: ·) <$> lexGo n cs := by
  cases hp <;> (rw [lexGo]; (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)])

theorem ident_dispatch (c : Char) (h : IsLower c) (n : Nat) (cs : List Char) :
    lexGo (n + 1) (c :: cs) =
      (Tok.ident (String.ofList (c :: cs.takeWhile isIdChar)) :: ·) <$> lexGo n (cs.dropWhile isIdChar) := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13⟩ :=
    alpha_dispatch c (.inr (lower_bounds c h))
  have hU : ¬ isUpper c = true := fun hh => by
    have := upper_bounds c ((isUpper_iff c).mp hh)
    have := lower_bounds c h
    omega
  have hL : isLower c = true := (isLower_iff c).mpr h
  rw [lexGo, ite_eq_right d1, ite_eq_right d2, ite_eq_right d3, ite_eq_right d4, ite_eq_right d5, ite_eq_right d6, ite_eq_right d7, ite_eq_right d8,
    ite_eq_right d9, ite_eq_right d10, ite_eq_right d11, ite_eq_right d12, ite_eq_right d13, ite_eq_right hU, ite_eq_left hL]

theorem typeName_dispatch (c : Char) (h : IsUpper c) (n : Nat) (cs : List Char) :
    lexGo (n + 1) (c :: cs) =
      (Tok.typeName (String.ofList (c :: cs.takeWhile isIdChar)) :: ·) <$> lexGo n (cs.dropWhile isIdChar) := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13⟩ :=
    alpha_dispatch c (.inl (upper_bounds c h))
  have hU : isUpper c = true := (isUpper_iff c).mpr h
  rw [lexGo, ite_eq_right d1, ite_eq_right d2, ite_eq_right d3, ite_eq_right d4, ite_eq_right d5, ite_eq_right d6, ite_eq_right d7, ite_eq_right d8,
    ite_eq_right d9, ite_eq_right d10, ite_eq_right d11, ite_eq_right d12, ite_eq_right d13, ite_eq_left hU]

theorem lexGo_complete : ∀ cs ts, Lexes cs ts → ∀ n, cs.length ≤ n → lexGo n cs = some ts := by
  intro cs ts h
  induction h with
  | nil => intro n _; rw [lexGo]
  | skip c cs ts hc _ ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rcases hc with rfl | rfl | rfl <;>
      (rw [lexGo, ite_eq_left (by decide)]; exact ih m (by simp at hn; omega))
  | newline cs ts _ ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [lexGo, ite_eq_right (by decide), ite_eq_left (by decide), ih m (by simp at hn; omega)]
    rfl
  | comment body rest ts hb hr _ ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    show lexGo (m + 1) ('#' :: (body ++ rest)) = _
    have hb' : ∀ d ∈ body, (d != '\n') = true := fun d hd => by simpa using hb d hd
    have hr' : ∀ d r, rest = d :: r → (d != '\n') = false := by
      intro d r e
      rcases hr with rfl | ⟨r', rfl⟩
      · simp at e
      · injection e with e1 _
        subst e1
        decide
    obtain ⟨_, hd⟩ := take_drop_append (· != '\n') body rest hb' hr'
    rw [lexGo, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), hd, ih m (by simp at hn; omega)]
    rfl
  | punct c t cs ts hp _ ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [punct_dispatch c t hp m cs, ih m (by simp at hn; omega)]
    rfl
  | arrow cs ts _ ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [lexGo]
    repeat rw [ite_eq_right (by decide)]
    rw [ite_eq_left (by decide), ite_eq_left (by simp)]
    simp only [List.tail_cons]
    rw [ih m (by simp at hn; omega)]
    rfl
  | minus cs ts hnot _ ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [lexGo]
    repeat rw [ite_eq_right (by decide)]
    rw [ite_eq_left (by decide)]
    have hh : ¬ (cs.head? == some '>') = true := by
      intro hh
      cases cs with
      | nil => simp at hh
      | cons d r => simp at hh; exact hnot r (by rw [hh])
    rw [ite_eq_right hh, ih m (by simp at hn; omega)]
    rfl
  | typeName c w rest ts hc hw hr _ ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    show lexGo (m + 1) (c :: (w ++ rest)) = _
    have hw' : ∀ d ∈ w, isIdChar d = true := fun d hd => (isIdChar_iff d).mpr (hw d hd)
    have hr' : ∀ d r, rest = d :: r → isIdChar d = false := by
      intro d r e
      exact isIdChar_false d (hr d r e)
    obtain ⟨ht, hd⟩ := take_drop_append isIdChar w rest hw' hr'
    rw [typeName_dispatch c hc, ht, hd, ih m (by simp at hn; omega)]
    rfl
  | ident c w rest ts hc hw hr _ ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    show lexGo (m + 1) (c :: (w ++ rest)) = _
    have hw' : ∀ d ∈ w, isIdChar d = true := fun d hd => (isIdChar_iff d).mpr (hw d hd)
    have hr' : ∀ d r, rest = d :: r → isIdChar d = false := by
      intro d r e
      exact isIdChar_false d (hr d r e)
    obtain ⟨ht, hd⟩ := take_drop_append isIdChar w rest hw' hr'
    rw [ident_dispatch c hc, ht, hd, ih m (by simp at hn; omega)]
    rfl


theorem lexGo_sound : ∀ n cs ts, lexGo n cs = some ts → Lexes cs ts := by
  intro n
  induction n with
  | zero =>
    intro cs ts h
    cases cs with
    | nil => rw [lexGo] at h; cases h; exact .nil
    | cons c cs => rw [lexGo] at h; cases h
  | succ n ih =>
    intro cs ts h
    cases cs with
    | nil => rw [lexGo] at h; cases h; exact .nil
    | cons c cs =>
      rw [lexGo] at h
      by_cases h1 : (c == ' ' || c == '\t' || c == '\r') = true
      · rw [ite_eq_left h1] at h
        refine .skip c cs ts ?_ (ih _ _ h)
        simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using h1
      rw [ite_eq_right h1] at h
      by_cases h2 : (c == '\n') = true
      · rw [ite_eq_left h2] at h
        obtain ⟨r, hr, rfl⟩ := map_cons_some h
        obtain rfl := beq_iff_eq.mp h2
        exact .newline cs r (ih _ _ hr)
      rw [ite_eq_right h2] at h
      by_cases h3 : (c == '#') = true
      · rw [ite_eq_left h3] at h
        obtain ⟨r, hr, rfl⟩ := map_cons_some h
        obtain rfl := beq_iff_eq.mp h3
        have := Lexes.comment (cs.takeWhile (· != '\n')) (cs.dropWhile (· != '\n')) r
          (takeWhile_mem cs) (dropWhile_head cs) (ih _ _ hr)
        rwa [show '#' :: cs.takeWhile (· != '\n') ++ cs.dropWhile (· != '\n') = '#' :: cs by simp] at this
      rw [ite_eq_right h3] at h
      -- 1 文字の記号
      by_cases h4 : (c == ':') = true
      · rw [ite_eq_left h4] at h
        obtain ⟨r, hr, rfl⟩ := map_cons_some h
        obtain rfl := beq_iff_eq.mp h4
        exact .punct ':' .colon cs r .colon (ih _ _ hr)
      rw [ite_eq_right h4] at h
      by_cases h5 : (c == '{') = true
      · rw [ite_eq_left h5] at h
        obtain ⟨r, hr, rfl⟩ := map_cons_some h
        obtain rfl := beq_iff_eq.mp h5
        exact .punct '{' .lbrace cs r .lbrace (ih _ _ hr)
      rw [ite_eq_right h5] at h
      by_cases h6 : (c == '}') = true
      · rw [ite_eq_left h6] at h
        obtain ⟨r, hr, rfl⟩ := map_cons_some h
        obtain rfl := beq_iff_eq.mp h6
        exact .punct '}' .rbrace cs r .rbrace (ih _ _ hr)
      rw [ite_eq_right h6] at h
      by_cases h7 : (c == '[') = true
      · rw [ite_eq_left h7] at h
        obtain ⟨r, hr, rfl⟩ := map_cons_some h
        obtain rfl := beq_iff_eq.mp h7
        exact .punct '[' .lbracket cs r .lbracket (ih _ _ hr)
      rw [ite_eq_right h7] at h
      by_cases h8 : (c == ']') = true
      · rw [ite_eq_left h8] at h
        obtain ⟨r, hr, rfl⟩ := map_cons_some h
        obtain rfl := beq_iff_eq.mp h8
        exact .punct ']' .rbracket cs r .rbracket (ih _ _ hr)
      rw [ite_eq_right h8] at h
      by_cases h9 : (c == '?') = true
      · rw [ite_eq_left h9] at h
        obtain ⟨r, hr, rfl⟩ := map_cons_some h
        obtain rfl := beq_iff_eq.mp h9
        exact .punct '?' .question cs r .question (ih _ _ hr)
      rw [ite_eq_right h9] at h
      by_cases h10 : (c == '!') = true
      · rw [ite_eq_left h10] at h
        obtain ⟨r, hr, rfl⟩ := map_cons_some h
        obtain rfl := beq_iff_eq.mp h10
        exact .punct '!' .excl cs r .excl (ih _ _ hr)
      rw [ite_eq_right h10] at h
      by_cases h11 : (c == '+') = true
      · rw [ite_eq_left h11] at h
        obtain ⟨r, hr, rfl⟩ := map_cons_some h
        obtain rfl := beq_iff_eq.mp h11
        exact .punct '+' .plus cs r .plus (ih _ _ hr)
      rw [ite_eq_right h11] at h
      by_cases h12 : (c == '*') = true
      · rw [ite_eq_left h12] at h
        obtain ⟨r, hr, rfl⟩ := map_cons_some h
        obtain rfl := beq_iff_eq.mp h12
        exact .punct '*' .star cs r .star (ih _ _ hr)
      rw [ite_eq_right h12] at h
      by_cases h13 : (c == '-') = true
      · rw [ite_eq_left h13] at h
        obtain rfl := beq_iff_eq.mp h13
        by_cases hh : (cs.head? == some '>') = true
        · rw [ite_eq_left hh] at h
          obtain ⟨r, hr, rfl⟩ := map_cons_some h
          cases cs with
          | nil => simp at hh
          | cons d cs' =>
            simp at hh
            subst hh
            exact .arrow cs' r (ih _ _ hr)
        · rw [ite_eq_right hh] at h
          obtain ⟨r, hr, rfl⟩ := map_cons_some h
          refine .minus cs r ?_ (ih _ _ hr)
          intro r' e
          subst e
          simp at hh
      rw [ite_eq_right h13] at h
      by_cases h14 : isUpper c = true
      · rw [ite_eq_left h14] at h
        obtain ⟨r, hr, rfl⟩ := map_cons_some h
        have := Lexes.typeName c (cs.takeWhile isIdChar) (cs.dropWhile isIdChar) r
          ((isUpper_iff c).mp h14) (fun d hd => (isIdChar_iff d).mp (take_mem _ cs d hd))
          (fun d r' e hd => by
            have h := drop_head _ cs d r' e
            have h' := (isIdChar_iff d).mpr hd
            rw [h] at h'
            cases h')
          (ih _ _ hr)
        rwa [show c :: cs.takeWhile isIdChar ++ cs.dropWhile isIdChar = c :: cs by simp] at this
      rw [ite_eq_right h14] at h
      by_cases h15 : isLower c = true
      · rw [ite_eq_left h15] at h
        obtain ⟨r, hr, rfl⟩ := map_cons_some h
        have := Lexes.ident c (cs.takeWhile isIdChar) (cs.dropWhile isIdChar) r
          ((isLower_iff c).mp h15) (fun d hd => (isIdChar_iff d).mp (take_mem _ cs d hd))
          (fun d r' e hd => by
            have h := drop_head _ cs d r' e
            have h' := (isIdChar_iff d).mpr hd
            rw [h] at h'
            cases h')
          (ih _ _ hr)
        rwa [show c :: cs.takeWhile isIdChar ++ cs.dropWhile isIdChar = c :: cs by simp] at this
      rw [ite_eq_right h15] at h
      cases h

/-- 字句解析は、字句規則と一致する。 -/
theorem lex_iff (cs : List Char) (ts : List Tok) : lex cs = some ts ↔ Lexes cs ts :=
  ⟨lexGo_sound _ cs ts, fun h => lexGo_complete cs ts h _ (Nat.le_refl _)⟩

end Natsuzora.Contract
