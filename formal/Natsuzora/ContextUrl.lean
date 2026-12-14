import Natsuzora.Spec.Html

/-! URL の検査（§4.7.4）の健全性：値の先頭に置いた変数展開が検査に通れば、ブラウザが取り出すスキームは、方針の許す
ものか、テンプレートに書かれたものである。 -/

namespace Natsuzora

theorem char_le_iff (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat :=
  ⟨fun h => UInt32.le_iff_toNat_le.mp (Char.le_def.mp h),
   fun h => Char.le_def.mpr (UInt32.le_iff_toNat_le.mpr h)⟩

theorem char_eq_iff (a b : Char) : a = b ↔ a.toNat = b.toNat :=
  ⟨fun h => by rw [h], fun h => Char.ext (UInt32.toNat_inj.mp h)⟩

theorem toNat_colon : ':'.toNat = 58 := rfl
theorem toNat_slash : '/'.toNat = 47 := rfl
theorem toNat_bslash : '\\'.toNat = 92 := rfl
theorem toNat_qmark : '?'.toNat = 63 := rfl
theorem toNat_hash : '#'.toNat = 35 := rfl
theorem toNat_tab : '\t'.toNat = 9 := rfl
theorem toNat_lf : '\n'.toNat = 10 := rfl
theorem toNat_cr : '\r'.toNat = 13 := rfl
theorem toNat_A : 'A'.toNat = 65 := rfl
theorem toNat_Z : 'Z'.toNat = 90 := rfl
theorem toNat_a : 'a'.toNat = 97 := rfl
theorem toNat_z : 'z'.toNat = 122 := rfl
theorem toNat_0 : '0'.toNat = 48 := rfl
theorem toNat_9 : '9'.toNat = 57 := rfl
theorem toNat_plus : '+'.toNat = 43 := rfl
theorem toNat_minus : '-'.toNat = 45 := rfl
theorem toNat_dot : '.'.toNat = 46 := rfl

theorem isUrlStop_iff (c : Char) :
    isUrlStop c = true ↔ c.toNat = 58 ∨ c.toNat = 47 ∨ c.toNat = 92 ∨ c.toNat = 63 ∨ c.toNat = 35 := by
  simp only [isUrlStop, isUrlTerm, Bool.or_eq_true, beq_iff_eq, char_eq_iff, toNat_colon, toNat_slash,
    toNat_bslash, toNat_qmark, toNat_hash]
  omega

theorem isTabOrNewline_iff (c : Char) :
    isTabOrNewline c = true ↔ c.toNat = 9 ∨ c.toNat = 10 ∨ c.toNat = 13 := by
  simp only [isTabOrNewline, Bool.or_eq_true, beq_iff_eq, char_eq_iff, toNat_tab, toNat_lf, toNat_cr]
  omega

theorem isAlpha_toNat_iff (c : Char) :
    isAlpha c = true ↔ (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122) := by
  simp only [isAlpha, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, char_le_iff, toNat_A, toNat_Z,
    toNat_a, toNat_z]
  omega

theorem isSchemeChar_iff (c : Char) :
    isSchemeChar c = true ↔ ((65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122)) ∨
      (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ c.toNat = 43 ∨ c.toNat = 45 ∨ c.toNat = 46 := by
  simp only [isSchemeChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, char_le_iff, toNat_0, toNat_9,
    beq_iff_eq, char_eq_iff, toNat_plus, toNat_minus, toNat_dot, isAlpha_toNat_iff]
  omega

theorem lowerAscii_toNat (c : Char) :
    (lowerAscii c).toNat = if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c.toNat + 32 else c.toNat := by
  unfold lowerAscii
  by_cases hA : 65 ≤ c.toNat ∧ c.toNat ≤ 90
  · have hc : ('A' ≤ c && c ≤ 'Z') = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, char_le_iff, toNat_A, toNat_Z]; exact hA
    have hv : (c.toNat + 32).isValidChar := by unfold Nat.isValidChar; left; omega
    rw [if_pos hc, if_pos hA]
    unfold Char.ofNat
    rw [dif_pos hv]
    rfl
  · have hc : ¬ (('A' ≤ c && c ≤ 'Z') = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, char_le_iff, toNat_A, toNat_Z]; exact hA
    rw [ite_cond_eq_false _ _ (by simpa using hc), ite_cond_eq_false _ _ (by simpa using hA)]

theorem lower_ws (c : Char) : decide ((lowerAscii c).toNat ≤ 0x20) = decide (c.toNat ≤ 0x20) := by
  rw [lowerAscii_toNat]; split <;> simp <;> omega

theorem lower_stop (c : Char) : isUrlStop (lowerAscii c) = isUrlStop c := by
  rw [Bool.eq_iff_iff, isUrlStop_iff, isUrlStop_iff, lowerAscii_toNat]; split <;> omega

theorem lower_tn (c : Char) : isTabOrNewline (lowerAscii c) = isTabOrNewline c := by
  rw [Bool.eq_iff_iff, isTabOrNewline_iff, isTabOrNewline_iff, lowerAscii_toNat]; split <;> omega

theorem lower_of_stop {c : Char} (h : isUrlStop c = true) : lowerAscii c = c := by
  rw [isUrlStop_iff] at h
  rw [char_eq_iff, lowerAscii_toNat]; split <;> omega

theorem stop_not_ws {c : Char} (h : isUrlStop c = true) : decide (c.toNat ≤ 0x20) = false := by
  rw [isUrlStop_iff] at h; simp; omega

theorem tn_ws {c : Char} (h : isTabOrNewline c = true) : decide (c.toNat ≤ 0x20) = true := by
  rw [isTabOrNewline_iff] at h; simp; omega

/-- 先頭を除かない正規化：タブと改行を除き、小文字にする。 -/
def nrm0 (l : List Char) : List Char := lowerName (l.filter fun c => !isTabOrNewline c)

theorem dropWhile_lower (l : List Char) :
    (lowerName l).dropWhile (fun (c : Char) => decide (c.toNat ≤ 0x20)) =
      lowerName (l.dropWhile fun (c : Char) => decide (c.toNat ≤ 0x20)) := by
  induction l with
  | nil => rfl
  | cons c r ih =>
    simp only [lowerName, List.map_cons, List.dropWhile_cons, lower_ws] at ih ⊢
    split
    · exact ih
    · rfl

theorem dropWhile_filter_comm (l : List Char) :
    (l.dropWhile fun (c : Char) => decide (c.toNat ≤ 0x20)).filter (fun c => !isTabOrNewline c) =
      (l.filter fun c => !isTabOrNewline c).dropWhile fun (c : Char) => decide (c.toNat ≤ 0x20) := by
  induction l with
  | nil => rfl
  | cons c r ih =>
    simp only [List.dropWhile_cons, List.filter_cons]
    by_cases hw : decide (c.toNat ≤ 0x20) = true
    · by_cases ht : isTabOrNewline c = true
      · simp [hw, ht, ih]
      · simp [hw, ht, ih]
    · have ht : isTabOrNewline c = false := by
        cases h : isTabOrNewline c with
        | false => rfl
        | true => exact absurd (tn_ws h) hw
      simp [hw, ht]

theorem urlNorm_eq (v : List Char) :
    urlNorm v = (nrm0 v).dropWhile fun (c : Char) => decide (c.toNat ≤ 0x20) := by
  unfold urlNorm nrm0
  rw [dropWhile_lower, dropWhile_filter_comm]

theorem find_dropWhile (l : List Char) :
    (l.dropWhile fun (c : Char) => decide (c.toNat ≤ 0x20)).find? isUrlStop = l.find? isUrlStop := by
  induction l with
  | nil => rfl
  | cons c r ih =>
    simp only [List.dropWhile_cons]
    by_cases hw : decide (c.toNat ≤ 0x20) = true
    · have : isUrlStop c = false := by
        cases h : isUrlStop c with
        | false => rfl
        | true => rw [stop_not_ws h] at hw; cases hw
      simp [hw, this, ih]
    · simp [hw]

theorem find_nrm0 (l : List Char) : (nrm0 l).find? isUrlStop = l.find? isUrlStop := by
  induction l with
  | nil => rfl
  | cons c r ih =>
    unfold nrm0 lowerName at ih ⊢
    simp only [List.filter_cons]
    by_cases ht : isTabOrNewline c = true
    · have : isUrlStop c = false := by
        rw [Bool.eq_false_iff]; intro h
        rw [isTabOrNewline_iff] at ht; rw [isUrlStop_iff] at h; omega
      simp [ht, this, ih]
    · have ht' : isTabOrNewline c = false := by simpa using ht
      by_cases hs : isUrlStop c = true
      · simp [ht', hs, lower_stop, lower_of_stop hs]
      · have hs' : isUrlStop c = false := by simpa using hs
        simp [ht', hs', lower_stop, ih]

theorem find_norm (l : List Char) : (urlNorm l).find? isUrlStop = l.find? isUrlStop := by
  rw [urlNorm_eq, find_dropWhile, find_nrm0]

theorem stop_of_scheme {c : Char} (h : isSchemeChar c = true) : isUrlStop c = false := by
  rw [isSchemeChar_iff] at h
  cases hs : isUrlStop c with
  | false => rfl
  | true => rw [isUrlStop_iff] at hs; omega

theorem isUrlStop_colon : isUrlStop ':' = true := by decide

theorem schemeScan_some {l sch : List Char} : ∀ {acc : List Char}, schemeScan acc l = some sch →
    ∃ mid r, sch = acc ++ mid ∧ l = mid ++ ':' :: r ∧ ∀ c ∈ mid, isSchemeChar c = true := by
  induction l with
  | nil => intro acc h; simp [schemeScan] at h
  | cons c l ih =>
    intro acc h
    simp only [schemeScan] at h
    by_cases hc : (c == ':') = true
    · simp only [hc, ite_true, Option.some.injEq] at h
      have hc' : c = ':' := by simpa using hc
      subst hc'; subst h
      exact ⟨[], l, by simp, by simp, by simp⟩
    · have hc' : (c == ':') = false := by simpa using hc
      simp only [hc', Bool.false_eq_true, ite_false] at h
      by_cases hs : isSchemeChar c = true
      · simp only [hs, ite_true] at h
        obtain ⟨mid, r, h1, h2, h3⟩ := ih h
        refine ⟨c :: mid, r, by simp [h1], by simp [h2], ?_⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hs
        · exact h3 d hd
      · simp [hs] at h

theorem browserScheme_some {v sch : List Char} (h : browserScheme v = some sch) :
    ∃ r, urlNorm v = sch ++ ':' :: r ∧ ∀ c ∈ sch, isSchemeChar c = true := by
  unfold browserScheme at h
  split at h
  · rename_i c r' hn
    split at h
    · rename_i ha
      obtain ⟨mid, r, h1, h2, h3⟩ := schemeScan_some h
      refine ⟨r, ?_, ?_⟩
      · rw [hn, h1, h2]; simp
      · intro d hd
        rw [h1] at hd
        rcases List.mem_append.mp hd with hd | hd
        · simp at hd; subst hd
          rw [isSchemeChar_iff]; exact Or.inl ((isAlpha_toNat_iff _).mp ha)
        · exact h3 d hd
    · simp at h
  · simp at h

theorem find_scheme_prefix {sch r : List Char} (hs : ∀ c ∈ sch, isSchemeChar c = true) :
    (sch ++ ':' :: r).find? isUrlStop = some ':' ∧
      ((sch ++ ':' :: r).takeWhile fun c => !isUrlStop c) = sch := by
  have hall : ∀ c ∈ sch, isUrlStop c = false := fun c hc => stop_of_scheme (hs c hc)
  have hfind : sch.find? isUrlStop = none := by
    rw [List.find?_eq_none]; intro c hc; simp [hall c hc]
  constructor
  · rw [List.find?_append, hfind]; simp [isUrlStop_colon]
  · rw [List.takeWhile_append_of_pos (by intro c hc; simp [hall c hc])]
    simp [isUrlStop_colon]

theorem bs_find_stop {W sch : List Char} (h : browserScheme W = some sch) :
    W.find? isUrlStop = some ':' ∧ (urlNorm W).takeWhile (fun c => !isUrlStop c) = sch := by
  obtain ⟨r, hn, hs⟩ := browserScheme_some h
  have := find_scheme_prefix (r := r) hs
  rw [hn]
  exact ⟨by rw [← find_norm, hn]; exact this.1, this.2⟩

theorem schemeScan_append {A : List Char} : ∀ {acc B : List Char}, (∃ c ∈ A, isUrlStop c = true) →
    schemeScan acc (A ++ B) = schemeScan acc A := by
  induction A with
  | nil => intro acc B h; obtain ⟨c, hc, _⟩ := h; simp at hc
  | cons c A ih =>
    intro acc B h
    simp only [List.cons_append, schemeScan]
    by_cases hc : (c == ':') = true
    · simp [hc]
    · have hc' : (c == ':') = false := by simpa using hc
      simp only [hc', Bool.false_eq_true, ite_false]
      by_cases hs : isSchemeChar c = true
      · simp only [hs, ite_true]
        apply ih
        obtain ⟨d, hd, hd'⟩ := h
        rcases List.mem_cons.mp hd with rfl | hd
        · rw [stop_of_scheme hs] at hd'; cases hd'
        · exact ⟨d, hd, hd'⟩
      · simp [hs]

theorem nrm0_append (V Y : List Char) : nrm0 (V ++ Y) = nrm0 V ++ nrm0 Y := by
  simp [nrm0, lowerName, List.filter_append]

theorem urlNorm_append_ne {V : List Char} (h : urlNorm V ≠ []) (Y : List Char) :
    urlNorm (V ++ Y) = urlNorm V ++ nrm0 Y := by
  have h' := h
  rw [urlNorm_eq] at h'
  have hne : ((nrm0 V).dropWhile fun (c : Char) => decide (c.toNat ≤ 0x20)).isEmpty = false := by
    cases hh : (nrm0 V).dropWhile (fun (c : Char) => decide (c.toNat ≤ 0x20)) with
    | nil => exact absurd hh h'
    | cons _ _ => rfl
  rw [urlNorm_eq (V ++ Y), nrm0_append, List.dropWhile_append, hne, urlNorm_eq V]
  simp

theorem bs_append_found {W : List Char} (h : W.find? isUrlStop ≠ none) (Y : List Char) :
    browserScheme (W ++ Y) = browserScheme W := by
  have hs : ∃ c ∈ urlNorm W, isUrlStop c = true := by
    rw [← find_norm] at h
    cases hf : (urlNorm W).find? isUrlStop with
    | none => rw [hf] at h; exact absurd rfl h
    | some c => exact ⟨c, List.mem_of_find?_eq_some hf, List.find?_some hf⟩
  have hne : urlNorm W ≠ [] := by
    intro he; rw [he] at hs; obtain ⟨c, hc, _⟩ := hs; simp at hc
  have hn := urlNorm_append_ne hne Y
  unfold browserScheme
  rw [hn]
  cases hw : urlNorm W with
  | nil => exact absurd hw hne
  | cons c r =>
    simp only [List.cons_append]
    by_cases ha : isAlpha c = true
    · simp only [ha, ite_true]
      apply schemeScan_append
      rw [hw] at hs
      obtain ⟨d, hd, hd'⟩ := hs
      rcases List.mem_cons.mp hd with rfl | hd
      · exfalso; rw [isAlpha_toNat_iff] at ha; rw [isUrlStop_iff] at hd'; omega
      · exact ⟨d, hd, hd'⟩
    · simp [ha]

/-- 値が、スキームについて安全：ブラウザが取り出すスキームは、方針が許すもの。 -/
def Gok (P : Policy) (W : List Char) : Prop :=
  ∀ sch, browserScheme W = some sch → schemeOk P sch = true

theorem Gok_append {P : Policy} {V X : List Char} (hV : Gok P V)
    (hX : V.find? isUrlStop = none → X.find? isUrlStop ≠ some ':') : Gok P (V ++ X) := by
  cases hv : V.find? isUrlStop with
  | some x =>
    intro sch hsch
    rw [bs_append_found (by simp [hv]) X] at hsch
    exact hV sch hsch
  | none =>
    intro sch hsch
    have := (bs_find_stop hsch).1
    rw [List.find?_append, hv] at this
    exact absurd (by simpa using this) (hX hv)

theorem urlNorm_snoc (V : List Char) (c : Char) :
    urlNorm (V ++ [c]) =
      if isTabOrNewline c = true then urlNorm V
      else if urlNorm V = [] then (if decide (c.toNat ≤ 0x20) = true then [] else [lowerAscii c])
      else urlNorm V ++ [lowerAscii c] := by
  rw [urlNorm_eq, nrm0_append, List.dropWhile_append]
  by_cases ht : isTabOrNewline c = true
  · have : nrm0 [c] = [] := by simp [nrm0, lowerName, ht]
    simp [this, ht, urlNorm_eq]
  · have ht' : isTabOrNewline c = false := by simpa using ht
    have h1 : nrm0 [c] = [lowerAscii c] := by simp [nrm0, lowerName, ht']
    rw [h1, if_neg ht, urlNorm_eq]
    by_cases hv : ((nrm0 V).dropWhile fun (c : Char) => decide (c.toNat ≤ 0x20)) = []
    · simp [hv, List.dropWhile_cons, lower_ws]
    · have : ((nrm0 V).dropWhile fun (c : Char) => decide (c.toNat ≤ 0x20)).isEmpty = false := by
        cases hh : (nrm0 V).dropWhile (fun (c : Char) => decide (c.toNat ≤ 0x20)) with
        | nil => exact absurd hh hv
        | cons _ _ => rfl
      simp [this, hv]

theorem foldlM_done (cs : List Char) : cs.foldlM urlStep .done = some .done := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [List.foldlM_cons, urlStep, ih]

theorem not_stop_of_not {c : Char} (h1 : isUrlTerm c = false) (h2 : (c == ':') = false) :
    isUrlStop c = false := by
  simp [isUrlStop, h1, h2]

theorem foldlM_urlStep_after : ∀ (cs : List Char) (u'' : UrlPos),
    cs.foldlM urlStep .afterData = some u'' →
    cs.find? isUrlStop ≠ some ':' ∧ (u'' = .afterData ∨ (u'' = .done ∧ cs.find? isUrlStop ≠ none)) := by
  intro cs
  induction cs with
  | nil => intro u'' h; simp at h; subst h; simp
  | cons c cs ih =>
    intro u'' h
    simp only [List.foldlM_cons] at h
    by_cases ht : isTabOrNewline c = true
    · have hs : isUrlStop c = false := by
        cases hh : isUrlStop c with
        | false => rfl
        | true => rw [isTabOrNewline_iff] at ht; rw [isUrlStop_iff] at hh; omega
      simp only [urlStep, ht, ite_true, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨h1, h2⟩ := ih u'' h
      refine ⟨by simpa [List.find?_cons, hs] using h1, ?_⟩
      rcases h2 with h2 | ⟨h2a, h2b⟩
      · exact Or.inl h2
      · exact Or.inr ⟨h2a, by simpa [List.find?_cons, hs] using h2b⟩
    · simp only [urlStep, ht, ite_false] at h
      by_cases hterm : isUrlTerm c = true
      · simp only [hterm, Bool.true_or, ite_true, Option.bind_eq_bind, Option.bind_some] at h
        have h' : cs.foldlM urlStep .done = some u'' := by simpa using h
        have hu' : u'' = .done := by rw [foldlM_done cs] at h'; simpa using h'.symm
        subst hu'
        have hst : isUrlStop c = true := by simp [isUrlStop, hterm]
        have hne : c ≠ ':' := by
          intro e; subst e; revert hterm; decide
        simp [List.find?_cons, hst, hne]
      · have hterm' : isUrlTerm c = false := by simpa using hterm
        by_cases hco : (c == ':') = true
        · simp [hterm', hco] at h
        · have hco' : (c == ':') = false := by simpa using hco
          by_cases hamp : (c == '&') = true
          · simp [hterm', hco', hamp] at h
          · have hamp' : (c == '&') = false := by simpa using hamp
            simp only [hterm', hco', hamp', Bool.or_false, Bool.false_eq_true, ite_false,
              Option.bind_eq_bind, Option.bind_some] at h
            have hs := not_stop_of_not hterm' hco'
            obtain ⟨h1, h2⟩ := ih u'' h
            refine ⟨by simpa [List.find?_cons, hs] using h1, ?_⟩
            rcases h2 with h2 | ⟨h2a, h2b⟩
            · exact Or.inl h2
            · exact Or.inr ⟨h2a, by simpa [List.find?_cons, hs] using h2b⟩

theorem foldlM_urlStep_head : ∀ (cs V p : List Char) (u'' : UrlPos),
    p = urlNorm V → p.find? isUrlStop = none →
    cs.foldlM urlStep (.head p) = some u'' →
    (∃ p', u'' = .head p' ∧ p' = urlNorm (V ++ cs) ∧ p'.find? isUrlStop = none) ∨
      (u'' = .done ∧ (V ++ cs).find? isUrlStop ≠ none) := by
  intro cs
  induction cs with
  | nil =>
    intro V p u'' hp hf h
    simp at h; subst h
    exact Or.inl ⟨p, rfl, by simpa using hp, hf⟩
  | cons c cs ih =>
    intro V p u'' hp hf h
    simp only [List.foldlM_cons] at h
    have hV : V.find? isUrlStop = none := by rw [← find_norm, ← hp]; exact hf
    have hassoc : V ++ c :: cs = (V ++ [c]) ++ cs := by simp
    by_cases ht : isTabOrNewline c = true
    · simp only [urlStep, ht, ite_true, Option.bind_eq_bind, Option.bind_some] at h
      have hn : p = urlNorm (V ++ [c]) := by rw [urlNorm_snoc, if_pos ht]; exact hp
      rw [hassoc]
      exact ih (V ++ [c]) p u'' hn hf h
    · have ht' : isTabOrNewline c = false := by simpa using ht
      simp only [urlStep, ht', Bool.false_eq_true, ite_false] at h
      by_cases hw : (p.isEmpty && decide (c.toNat ≤ 0x20)) = true
      · simp only [hw, ite_true, Option.bind_eq_bind, Option.bind_some] at h
        have hp0 : p = [] := by
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hw; exact hw.1
        have hc : decide (c.toNat ≤ 0x20) = true := by
          simp only [Bool.and_eq_true] at hw; exact hw.2
        have hn : p = urlNorm (V ++ [c]) := by
          rw [urlNorm_snoc, if_neg (by simpa using ht'), ← hp, hp0, if_pos rfl, if_pos hc]
        rw [hassoc]
        exact ih (V ++ [c]) p u'' hn hf h
      · simp only [hw, Bool.false_eq_true, ite_false] at h
        by_cases hst : (isUrlTerm c || c == ':') = true
        · simp only [hst, ite_true, Option.bind_eq_bind, Option.bind_some] at h
          have h' : cs.foldlM urlStep .done = some u'' := by simpa using h
          have hu : u'' = .done := by rw [foldlM_done cs] at h'; simpa using h'.symm
          subst hu
          refine Or.inr ⟨rfl, ?_⟩
          have : isUrlStop c = true := by simpa [isUrlStop, Bool.or_comm] using hst
          simp [List.find?_append, hV, List.find?_cons, this]
        · have hst' : (isUrlTerm c || c == ':') = false := by simpa using hst
          have hterm : isUrlTerm c = false := by simp at hst'; exact hst'.1
          have hco : (c == ':') = false := by simp at hst'; simpa using hst'.2
          simp only [hst, Bool.false_eq_true, ite_false] at h
          by_cases hamp : (c == '&') = true
          · simp [hamp] at h
          · have hamp' : (c == '&') = false := by simpa using hamp
            simp only [hamp', Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_some] at h
            have hnst : isUrlStop (lowerAscii c) = false := by rw [lower_stop]; exact not_stop_of_not hterm hco
            have hn : p ++ [lowerAscii c] = urlNorm (V ++ [c]) := by
              rw [urlNorm_snoc, if_neg (by simpa using ht')]
              by_cases hp0 : urlNorm V = []
              · have : p = [] := by rw [hp, hp0]
                have hnw : decide (c.toNat ≤ 0x20) = false := by
                  simp only [Bool.and_eq_true, List.isEmpty_iff, this, true_and] at hw
                  simpa using hw
                rw [if_pos hp0, hnw]; simp [this]
              · rw [if_neg hp0, hp]
            have hf' : (p ++ [lowerAscii c]).find? isUrlStop = none := by
              simp [List.find?_append, hf, List.find?_cons, hnst]
            rw [hassoc]
            exact ih (V ++ [c]) (p ++ [lowerAscii c]) u'' hn hf' h

/-! ### 値の組み立て

URL の値は、テンプレートのテキストと、データ（変数展開）の列。テキストは `urlStep` で、データは、状態に応じた
`urlOk`（`varOk` と同じ検査）で読む。 -/

/-- 値の部品：テンプレートのテキスト（字句解析で読む）か、変数展開のデータ（エスケープする前の値）。 -/
inductive UPiece where
  | txt (s : String)
  | dat (s : String)

def UPiece.chars : UPiece → List Char
  | .txt s => s.toList
  | .dat s => s.toList

/-- データ 1 つを読む。`varOk` と `varNext` の、URL の値の位置の部分。 -/
def urlData (P : Policy) : UrlPos → String → Option UrlPos
  | .head p, s => if urlOk P (some p) s then some .afterData else none
  | .afterData, s => if urlOk P none s then some .afterData else none
  | .done, _ => some .done

/-- 部品の列を、状態 `u` から読む。`none` は、文脈エラー。 -/
def urlRun (P : Policy) : UrlPos → List UPiece → Option UrlPos
  | u, [] => some u
  | u, .txt s :: r => (s.toList.foldlM urlStep u).bind fun u' => urlRun P u' r
  | u, .dat s :: r => (urlData P u s).bind fun u' => urlRun P u' r

/-- 部品を並べた値。 -/
def flat (ps : List UPiece) : List Char := ps.flatMap UPiece.chars

/-- 先頭から、最初のデータまでの、テンプレートのテキスト。 -/
def leadText : List UPiece → List Char
  | .txt s :: r => s.toList ++ leadText r
  | _ => []

theorem urlOk_none_find {P : Policy} {s : String} (h : urlOk P none s = true) :
    s.toList.find? isUrlStop ≠ some ':' := by
  intro hf
  have h1 : (lowerName (s.toList.filter fun c => !isTabOrNewline c)).find? isUrlStop = some ':' := by
    rw [← hf]; exact find_nrm0 s.toList
  unfold urlOk at h
  simp only at h
  rw [h1] at h
  simp at h

theorem urlOk_t_nil {V : List Char} (s : String) (hp : urlNorm V = []) :
    (lowerName (s.toList.filter fun c => !isTabOrNewline c)).dropWhile
      (fun (c : Char) => decide (c.toNat ≤ 0x20)) = urlNorm (V ++ s.toList) := by
  show (nrm0 s.toList).dropWhile _ = _
  rw [urlNorm_eq (V ++ s.toList), nrm0_append, List.dropWhile_append]
  have : ((nrm0 V).dropWhile fun (c : Char) => decide (c.toNat ≤ 0x20)).isEmpty = true := by
    rw [← urlNorm_eq, hp]; rfl
  simp [this]

theorem urlOk_t_cons {V : List Char} (s : String) (hne : urlNorm V ≠ []) :
    urlNorm V ++ lowerName (s.toList.filter fun c => !isTabOrNewline c) = urlNorm (V ++ s.toList) := by
  rw [urlNorm_append_ne hne]; rfl

theorem head_data {P : Policy} {V p : List Char} {s : String} (hp : p = urlNorm V)
    (h : urlOk P (some p) s = true) : Gok P (V ++ s.toList) := by
  intro sch hsch
  have hb := bs_find_stop hsch
  unfold urlOk at h
  cases p with
  | nil =>
    have ht := urlOk_t_nil s hp.symm
    simp only at h
    rw [ht, find_norm, hb.1] at h
    simp only at h
    rw [hb.2] at h
    exact h
  | cons c cs =>
    have hne : urlNorm V ≠ [] := by rw [← hp]; simp
    have ht := urlOk_t_cons s hne
    simp only at h
    rw [← hp] at ht
    rw [ht, find_norm, hb.1] at h
    simp only at h
    rw [hb.2] at h
    exact h

theorem run_after (P : Policy) : ∀ (ps : List UPiece) (u u' : UrlPos) (V : List Char),
    Gok P V → (u = .afterData ∨ (u = .done ∧ V.find? isUrlStop ≠ none)) →
    urlRun P u ps = some u' → Gok P (V ++ flat ps) := by
  intro ps
  induction ps with
  | nil => intro u u' V hg _ _; simpa [flat] using hg
  | cons piece r ih =>
    intro u u' V hg hu h
    cases piece with
    | txt s =>
      simp only [urlRun, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨u1, hu1, h⟩ := h
      have hassoc : V ++ flat (UPiece.txt s :: r) = (V ++ s.toList) ++ flat r := by
        simp [flat, UPiece.chars]
      rw [hassoc]
      rcases hu with rfl | ⟨rfl, hfound⟩
      · obtain ⟨hne, hst⟩ := foldlM_urlStep_after _ _ hu1
        refine ih u1 u' (V ++ s.toList) (Gok_append hg (fun _ => hne)) ?_ h
        rcases hst with rfl | ⟨rfl, hs⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨rfl, ?_⟩
          intro hf
          rw [List.find?_append] at hf
          cases hv : V.find? isUrlStop with
          | some x => rw [hv] at hf; simp at hf
          | none => rw [hv] at hf; exact hs (by simpa using hf)
      · rw [foldlM_done] at hu1
        have : u1 = .done := by simpa using hu1.symm
        subst this
        refine ih .done u' (V ++ s.toList) (Gok_append hg (fun hv => absurd hv hfound)) ?_ h
        refine Or.inr ⟨rfl, ?_⟩
        intro hf
        rw [List.find?_append] at hf
        cases hv : V.find? isUrlStop with
        | some x => rw [hv] at hf; simp at hf
        | none => exact hfound hv
    | dat s =>
      simp only [urlRun, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨u1, hu1, h⟩ := h
      have hassoc : V ++ flat (UPiece.dat s :: r) = (V ++ s.toList) ++ flat r := by
        simp [flat, UPiece.chars]
      rw [hassoc]
      rcases hu with rfl | ⟨rfl, hfound⟩
      · simp only [urlData] at hu1
        split at hu1
        · rename_i hok
          simp only [Option.some.injEq] at hu1
          subst hu1
          exact ih .afterData u' (V ++ s.toList)
            (Gok_append hg (fun _ => urlOk_none_find hok)) (Or.inl rfl) h
        · simp at hu1
      · simp only [urlData, Option.some.injEq] at hu1
        subst hu1
        refine ih .done u' (V ++ s.toList) (Gok_append hg (fun hv => absurd hv hfound)) ?_ h
        refine Or.inr ⟨rfl, ?_⟩
        intro hf
        rw [List.find?_append] at hf
        cases hv : V.find? isUrlStop with
        | some x => rw [hv] at hf; simp at hf
        | none => exact hfound hv

theorem run_head (P : Policy) : ∀ (ps : List UPiece) (V p : List Char) (u' : UrlPos),
    p = urlNorm V → p.find? isUrlStop = none → urlRun P (.head p) ps = some u' →
    ∀ sch, browserScheme (V ++ flat ps) = some sch →
      schemeOk P sch = true ∨ browserScheme (V ++ leadText ps) = some sch := by
  intro ps
  induction ps with
  | nil => intro V p u' _ _ _ sch hb; right; simpa [flat, leadText] using hb
  | cons piece r ih =>
    intro V p u' hp hf h sch hb
    cases piece with
    | txt s =>
      simp only [urlRun, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨u1, hu1, h⟩ := h
      have hassoc1 : V ++ flat (UPiece.txt s :: r) = (V ++ s.toList) ++ flat r := by
        simp [flat, UPiece.chars]
      have hassoc2 : V ++ leadText (UPiece.txt s :: r) = (V ++ s.toList) ++ leadText r := by
        simp [leadText]
      rw [hassoc1] at hb
      rw [hassoc2]
      rcases foldlM_urlStep_head s.toList V p u1 hp hf hu1 with ⟨p', rfl, hp', hf'⟩ | ⟨rfl, hfound⟩
      · exact ih (V ++ s.toList) p' u' hp' hf' h sch hb
      · right
        rw [bs_append_found hfound] at hb ⊢
        exact hb
    | dat s =>
      simp only [urlRun, urlData, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨u1, hu1, h⟩ := h
      split at hu1
      · rename_i hok
        simp only [Option.some.injEq] at hu1
        subst hu1
        have hg := head_data hp hok
        left
        exact run_after P r .afterData u' (V ++ s.toList) hg (Or.inl rfl) h sch
          (by simpa [flat, UPiece.chars] using hb)
      · simp at hu1

/-- URL の検査の健全性（§4.7.4）：値の部品の列が、文脈エラーなく読めたとき、ブラウザがその値から取り出すスキームは、
方針の許すスキームか、最初のデータより前のテンプレートのテキストだけで決まるスキームである。 -/
theorem url_scheme_sound_core (P : Policy) (ps : List UPiece) (u' : UrlPos)
    (h : urlRun P (.head []) ps = some u') (sch : List Char)
    (hb : browserScheme (flat ps) = some sch) :
    schemeOk P sch = true ∨ browserScheme (leadText ps) = some sch := by
  simpa using run_head P ps [] [] u' (by simp [urlNorm, lowerName]) rfl h sch (by simpa using hb)

/-- 値の部品の読み方は、解析と同じ：URL の値の中で、データを 1 つ読む（`urlData`）のは、`varOk` の検査に通り、
`varNext` で進めることである。 -/
theorem urlData_varOk (P : Policy) (e : List Char) (i : Bool) (n : List Char) (q : Quote) (u : UrlPos)
    (s : String) (u' : UrlPos) :
    urlData P u s = some u' ↔
      (varOk P (.tag e i (.quoted n q .url u)) s = true ∧
        varNext (.tag e i (.quoted n q .url u)) = .tag e i (.quoted n q .url u')) := by
  cases u with
  | head p =>
    simp only [urlData, varOk, varNext]
    by_cases h : urlOk P (some p) s = true
    · simp [h, eq_comm]
    · simp [h]
  | afterData =>
    simp only [urlData, varOk, varNext]
    by_cases h : urlOk P none s = true
    · simp [h, eq_comm]
    · simp [h]
  | done => simp [urlData, varOk, varNext, eq_comm]

/-- 値の中のテンプレートのテキスト 1 文字は、`htmlStep` では `urlStep`（閉じる引用符を除く）。 -/
theorem htmlStep_urlValue (P : Policy) (e : List Char) (i : Bool) (n : List Char) (q : Quote) (u : UrlPos)
    (c : Char) (hc : (c == quoteChar q) = false) :
    htmlStep P (.tag e i (.quoted n q .url u)) c =
      (urlStep u c).map fun u' => .tag e i (.quoted n q .url u') := by
  simp [htmlStep, tagStep, hc, kindTracks]

end Natsuzora
