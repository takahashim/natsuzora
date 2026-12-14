import Natsuzora.Spec.Html

/-! 出力の文脈の検査（§4.7）の「床」：方針 `P` を変えても越えられない性質の証明。
主張は `Theorems.lean` に並べる。 -/

namespace Natsuzora

/-- `script` と `style` の生テキストには、終了タグのどこまで読んでいても、変数展開を書けない。 -/
theorem varPos_script_style (k : Nat) :
    varPos (.raw "script".toList k) = false ∧ varPos (.raw "style".toList k) = false := by
  simp [varPos]

/-- 変数展開を書ける生テキストは、終了タグを読み始める前で、`script` でも `style` でもない。 -/
theorem varPos_raw {name : List Char} {k : Nat} (h : varPos (.raw name k) = true) :
    k = 0 ∧ name ≠ "script".toList ∧ name ≠ "style".toList := by
  simp [varPos] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- 方針の許すスキームでも、`javascript` と `vbscript` は通らない。 -/
theorem schemeOk_floor (P : Policy) {sch : List Char} (h : schemeOk P sch = true) :
    sch ≠ "javascript".toList ∧ sch ≠ "vbscript".toList := by
  simp only [schemeOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1, h.1.2⟩

/-- `javascript` と `vbscript` の文字は、URL の区切りではない。 -/
theorem not_urlStop_of_script {sch : List Char} (hs : sch = "javascript".toList ∨ sch = "vbscript".toList) :
    ∀ c ∈ sch, isUrlStop c = false := by
  rcases hs with rfl | rfl <;> decide

theorem scheme_prefix {sch r : List Char} (hs : sch = "javascript".toList ∨ sch = "vbscript".toList) :
    (sch ++ ':' :: r).find? isUrlStop = some ':' ∧
      ((sch ++ ':' :: r).takeWhile fun c => !isUrlStop c) = sch := by
  have hall := not_urlStop_of_script hs
  have hfind : sch.find? isUrlStop = none := by
    rw [List.find?_eq_none]; intro c hc; simp [hall c hc]
  constructor
  · rw [List.find?_append, hfind]; simp [isUrlStop]
  · rw [List.takeWhile_append_of_pos (by intro c hc; simp [hall c hc])]
    simp [isUrlStop]

/-- 値が `javascript:` か `vbscript:` で始まるとき、`urlOk` は通さない（値の先頭の検査）。
`t` は、検査する値（接頭辞とタブと改行を除いた値をつないだもの）。 -/
theorem urlOk_script_scheme (P : Policy) (p : List Char) (s : String) (t : List Char)
    (ht : t = match p with
      | [] => (lowerName (s.toList.filter fun c => !isTabOrNewline c)).dropWhile
          (fun (c : Char) => decide (c.toNat ≤ 0x20))
      | _ => p ++ lowerName (s.toList.filter fun c => !isTabOrNewline c))
    (sch r : List Char) (hs : sch = "javascript".toList ∨ sch = "vbscript".toList)
    (htr : t = sch ++ ':' :: r) : urlOk P (some p) s = false := by
  obtain ⟨hf, ht'⟩ := scheme_prefix (r := r) hs
  have hsch : schemeOk P sch = false := by
    rcases hs with rfl | rfl <;> simp [schemeOk]
  unfold urlOk
  rw [← htr] at hf ht'
  rcases p with _ | ⟨c, cs⟩
  · simp only at ht ⊢
    rw [← ht, hf]; simp only; rw [ht']; exact hsch
  · simp only at ht ⊢
    rw [← ht, hf]; simp only; rw [ht']; exact hsch

end Natsuzora
