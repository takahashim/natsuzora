import Natsuzora.Independent

/-! 出力の文脈の解析（§4.7）と、実際の出力の対応の基本の補題。テンプレートのテキストの 1 文字を解析で読んだ状態は、
出力として `bStep` で読んだ状態に一致し（URL の値の位置を除く。`bStep_sim`）、変数展開を書ける状態では、エスケープした
データを読んでも状態は変わらない（`bFeed_escape`）。出力の全体についての主張は `ContextValue.lean`、`ContextTrace.lean`。 -/

namespace Natsuzora

theorem eraseUrl_idem (st : Html) : eraseUrl (eraseUrl st) = eraseUrl st := by
  cases st with
  | tag e i pos => cases pos <;> first | rfl | (rename_i n q k u; cases k <;> rfl)
  | _ => rfl

theorem eraseUrl_of_not_quoted {st : Html}
    (h : ∀ name isEnd n q k u, st ≠ .tag name isEnd (.quoted n q k u)) : eraseUrl st = st := by
  cases st with
  | tag e i pos =>
    cases pos with
    | quoted n q k u => exact absurd rfl (h e i n q k u)
    | _ => rfl
  | _ => rfl

theorem bStep_sim {st st' : Html} {c : Char} (h : htmlStep P st c = some st') :
    bStep P (eraseUrl st) c = eraseUrl st' := by
  by_cases hq : ∃ name isEnd n q k u, st = .tag name isEnd (.quoted n q k u)
  · obtain ⟨name, isEnd, n, q, k, u, rfl⟩ := hq
    simp only [htmlStep, tagStep] at h
    by_cases hc : (c == quoteChar q) = true
    · simp only [hc, ite_true, Option.some.injEq] at h
      subst h
      cases k <;> simp [bStep, eraseUrl, hc, kindTracks]
    · simp only [hc, Bool.false_eq_true, ite_false] at h
      by_cases ht : kindTracks k = true
      · simp only [ht, ite_true] at h
        cases hu : urlStep u c with
        | none => simp [hu] at h
        | some u' =>
          simp only [hu, Option.map_some, Option.some.injEq] at h
          subst h
          simp [bStep, eraseUrl, hc, ht]
      · simp only [ht, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst h
        simp [bStep, eraseUrl, hc, ht]
  · have hn : ∀ name isEnd n q k u, st ≠ .tag name isEnd (.quoted n q k u) := by
      intro name isEnd n q k u he; exact hq ⟨name, isEnd, n, q, k, u, he⟩
    rw [eraseUrl_of_not_quoted hn]
    have : bStep P st c = eraseUrl st' := by
      cases st with
      | tag name isEnd pos =>
        cases pos with
        | quoted n q k u => exact absurd rfl (hn name isEnd n q k u)
        | _ => simp only [bStep, h, Option.getD_some]
      | _ => simp only [bStep, h, Option.getD_some]
    exact this

theorem ofNat_lower_ne_lt (c : Char) (h1 : 'A' ≤ c) (h2 : c ≤ 'Z') : Char.ofNat (c.toNat + 32) ≠ '<' := by
  intro h
  have b2 : c.toNat ≤ 90 := UInt32.le_iff_toNat_le.mp (Char.le_def.mp h2)
  have b1 : 65 ≤ c.toNat := UInt32.le_iff_toNat_le.mp (Char.le_def.mp h1)
  have hv : (c.toNat + 32).isValidChar := by
    unfold Nat.isValidChar; left; omega
  have := congrArg Char.toNat h
  simp [Char.ofNat, hv] at this
  have e : (c.toNat + 32) = 60 := this
  omega

/-- `lowerAscii` で `<` になるのは、`<` だけ。 -/
theorem lowerAscii_eq_lt {c : Char} (h : lowerAscii c = '<') : c = '<' := by
  unfold lowerAscii at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact absurd h (ofNat_lower_ne_lt c hc.1 hc.2)
  · exact h

/-- 変数展開を書ける状態で、エスケープした文字を 1 つ読んでも、状態は変わらない。 -/
theorem bStep_fixed {st : Html} (hv : varPos st = true) {c : Char}
    (h1 : c ≠ '<') (h2 : c ≠ '>') (h3 : c ≠ '"') (h4 : c ≠ '\'') :
    bStep P (eraseUrl st) c = eraseUrl st := by
  cases st with
  | data => simp [bStep, eraseUrl, htmlStep, h1]
  | bogus => simp [bStep, eraseUrl, htmlStep, h2]
  | plaintext => simp [bStep, eraseUrl, htmlStep]
  | raw name k =>
    simp only [varPos, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨rfl, _⟩, _⟩ := hv
    have hl : lowerAscii c ≠ '<' := fun h => h1 (lowerAscii_eq_lt h)
    simp [bStep, eraseUrl, htmlStep, rawStep, hl, h1]
  | tag name isEnd pos =>
    cases pos with
    | quoted n q k u =>
      have hq : (c == quoteChar q) = false := by
        cases q <;> simp [quoteChar, h3, h4]
      cases k <;> simp [bStep, eraseUrl, hq, kindTracks]
    | _ => simp [varPos] at hv
  | tagOpen => simp [varPos] at hv
  | endTagOpen => simp [varPos] at hv
  | markup _ => simp [varPos] at hv
  | comment _ => simp [varPos] at hv

theorem foldl_fixed (b : Html) (l : List Char) (h : ∀ c ∈ l, bStep P b c = b) :
    l.foldl (bStep P) b = b := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldl_cons, h c (List.mem_cons_self ..)]
    exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd))

/-- 変数展開を書ける状態では、エスケープしたデータを出力しても、状態は変わらない。 -/
theorem bFeed_escape {st : Html} (hv : varPos st = true) (s : String) :
    bFeed P (eraseUrl st) (escape s) = eraseUrl st := by
  unfold bFeed
  apply foldl_fixed
  intro c hc
  obtain ⟨h1, h2, h3, h4⟩ := escape_no_special s c hc
  exact bStep_fixed hv h1 h2 h3 h4

theorem varPos_eraseUrl (st : Html) : varPos (eraseUrl st) = varPos st := by
  cases st with
  | tag e i pos =>
    cases pos with
    | quoted n q k u => cases k <;> rfl
    | _ => rfl
  | _ => rfl

/-! ### 解析の結果の分解 -/

theorem analyzeNodes_cons {P : Policy} {st e : Html} {n : Node} {ns : List Node}
    (h : analyzeNodes P st (n :: ns) = some e) :
    ∃ m, analyzeNode P st n = some m ∧ analyzeNodes P m ns = some e := by
  cases hn : analyzeNode P st n with
  | none => simp [analyzeNodes, hn] at h
  | some m => exact ⟨m, rfl, by simpa [analyzeNodes, hn] using h⟩

theorem afterNode_eq {P : Policy} {st m : Html} {n : Node} (h : analyzeNode P st n = some m) :
    afterNode P st n = m := by
  simp [afterNode, h]

theorem analyzeNode_var {P : Policy} {st e : Html} {p : Path} {m : Modifier}
    (h : analyzeNode P st (.var p m) = some e) : varAllowed P st = true ∧ e = varNext st := by
  simp only [analyzeNode] at h
  split at h
  · rename_i hv; simp only [Option.some.injEq] at h; exact ⟨hv, h.symm⟩
  · simp at h

theorem varPos_of_allowed {P : Policy} {st : Html} (h : varAllowed P st = true) : varPos st = true := by
  simp only [varAllowed, Bool.and_eq_true] at h; exact h.1.1

theorem analyzeNode_text {P : Policy} {st e : Html} {s : String}
    (h : analyzeNode P st (.text s) = some e) : htmlFeed P st s = some e := by
  simpa [analyzeNode] using h

theorem analyzeNode_includeN {P : Policy} {st e : Html} {name : String} {args : List (String × Path)}
    (h : analyzeNode P st (.includeN name args) = some e) : st = .data ∧ e = .data := by
  simp only [analyzeNode] at h
  split at h
  · rename_i hs; simp only [Option.some.injEq] at h; exact ⟨by simpa using hs, h.symm⟩
  · simp at h

end Natsuzora
