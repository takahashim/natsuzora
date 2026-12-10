import Natsuzora.Error

/-! UTF-8 の仕様（`spec/spec.md` 2.0、RFC 3629）。

バイトは、`0` 以上 `255` 以下の自然数として書く（範囲の外の値は、どの規則にも合わないので、
有効にならない）。

**有効な UTF-8**（`ValidUtf8`）は、文字（Unicode のスカラー値）の列の符号化として現れるバイト列である
（Unicode 標準 D85、D86 の「整形式」）。1 文字の符号化（`encodeScalar`）は、RFC 3629 §3 の表のとおりで、
最短の形だけを作り、サロゲート（`U+D800`〜`U+DFFF`）と `U+10FFFF` を超える値には、文字が存在しない。
これによって、過長表現、サロゲート、範囲外、途中で切れた列が、有効でない。

**復号関数**（`decodeUtf8`）は、RFC 3629 の表 3-7（先頭バイトと続きバイトの範囲）を、そのまま
書いたもので、符号化とは別の形をしている。`decodeUtf8_iff` で、成功する入力が有効な列とちょうど一致し、
結果が元の文字の列になることを示す。 -/

namespace Natsuzora

/-- 文字（のコードポイント）が、1〜4 バイトのどれになるか、RFC 3629 §3 の表のとおりに符号化する。 -/
def encodeScalar (n : Nat) : List Nat :=
  if n ≤ 0x7F then [n]
  else if n ≤ 0x7FF then [0xC0 + n / 64, 0x80 + n % 64]
  else if n ≤ 0xFFFF then [0xE0 + n / 4096, 0x80 + n / 64 % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + n / 4096 % 64, 0x80 + n / 64 % 64, 0x80 + n % 64]

/-- 文字の列の符号化。 -/
def encodeChars : List Char → List Nat
  | [] => []
  | c :: cs => encodeScalar c.toNat ++ encodeChars cs

/-- 有効な UTF-8：文字の列の符号化として現れるバイト列。 -/
def ValidUtf8 (bs : List Nat) : Prop := ∃ cs : List Char, encodeChars cs = bs

/-- 3 バイトの 2 番目の範囲：`E0` は `A0`〜`BF`、`ED` は `80`〜`9F`（サロゲートを除く）、ほかは `80`〜`BF`。 -/
abbrev Mid3 (b1 b2 : Nat) : Prop :=
  (b1 = 0xE0 ∧ 0xA0 ≤ b2 ∧ b2 ≤ 0xBF) ∨ (b1 = 0xED ∧ 0x80 ≤ b2 ∧ b2 ≤ 0x9F) ∨
    (b1 ≠ 0xE0 ∧ b1 ≠ 0xED ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF)

/-- 4 バイトの 2 番目の範囲：`F0` は `90`〜`BF`（過長を除く）、`F4` は `80`〜`8F`（`U+10FFFF` まで）、ほかは `80`〜`BF`。 -/
abbrev Mid4 (b1 b2 : Nat) : Prop :=
  (b1 = 0xF0 ∧ 0x90 ≤ b2 ∧ b2 ≤ 0xBF) ∨ (b1 = 0xF4 ∧ 0x80 ≤ b2 ∧ b2 ≤ 0x8F) ∨
    (b1 ≠ 0xF0 ∧ b1 ≠ 0xF4 ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF)

/-- 先頭の 1 文字を復号する（RFC 3629 の表 3-7）。成功すれば、コードポイントと、残りのバイト。 -/
def decodeStep : List Nat → Option (Nat × List Nat)
  | [] => none
  | b1 :: r =>
    if b1 ≤ 0x7F then some (b1, r)
    else if 0xC2 ≤ b1 ∧ b1 ≤ 0xDF then
      match r with
      | b2 :: r' =>
        if 0x80 ≤ b2 ∧ b2 ≤ 0xBF then some ((b1 - 0xC0) * 64 + (b2 - 0x80), r') else none
      | _ => none
    else if 0xE0 ≤ b1 ∧ b1 ≤ 0xEF then
      match r with
      | b2 :: b3 :: r' =>
        if Mid3 b1 b2 ∧ (0x80 ≤ b3 ∧ b3 ≤ 0xBF)
        then some ((b1 - 0xE0) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80), r') else none
      | _ => none
    else if 0xF0 ≤ b1 ∧ b1 ≤ 0xF4 then
      match r with
      | b2 :: b3 :: b4 :: r' =>
        if Mid4 b1 b2 ∧ (0x80 ≤ b3 ∧ b3 ≤ 0xBF) ∧ (0x80 ≤ b4 ∧ b4 ≤ 0xBF)
        then some ((b1 - 0xF0) * 262144 + (b2 - 0x80) * 4096 + (b3 - 0x80) * 64 + (b4 - 0x80), r')
        else none
      | _ => none
    else none

/-- バイト列の全体を、コードポイントの列に復号する。`fuel` は、バイト列の長さ以上あれば足りる
（1 歩ごとに 1 バイト以上進む）。 -/
def decodeCP : Nat → List Nat → Option (List Nat)
  | _, [] => some []
  | 0, _ :: _ => none
  | k + 1, bs@(_ :: _) =>
    match decodeStep bs with
    | some (c, r) => (decodeCP k r).map (c :: ·)
    | none => none

/-- バイト列を文字の列に復号する。無効なら `none`。 -/
def decodeUtf8 (bs : List Nat) : Option (List Char) :=
  (decodeCP bs.length bs).map (·.map Char.ofNat)

/-! ### 1 文字の符号化と復号 -/

/-- スカラー値：サロゲートと、`U+10FFFF` を超える値を除く。 -/
def IsScalar (n : Nat) : Prop := n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000)

theorem enc1 {n : Nat} (h : n ≤ 0x7F) : encodeScalar n = [n] := by
  unfold encodeScalar; rw [ite_eq_left h]

theorem enc2 {n : Nat} (h1 : 0x7F < n) (h2 : n ≤ 0x7FF) :
    encodeScalar n = [0xC0 + n / 64, 0x80 + n % 64] := by
  unfold encodeScalar; rw [ite_eq_right (by omega), ite_eq_left h2]

theorem enc3 {n : Nat} (h1 : 0x7FF < n) (h2 : n ≤ 0xFFFF) :
    encodeScalar n = [0xE0 + n / 4096, 0x80 + n / 64 % 64, 0x80 + n % 64] := by
  unfold encodeScalar; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

theorem enc4 {n : Nat} (h1 : 0xFFFF < n) :
    encodeScalar n = [0xF0 + n / 262144, 0x80 + n / 4096 % 64, 0x80 + n / 64 % 64, 0x80 + n % 64] := by
  unfold encodeScalar; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- 符号化した 1 文字は、そのまま復号できる。 -/
theorem decodeStep_encode {n : Nat} (hv : IsScalar n) (r : List Nat) :
    decodeStep (encodeScalar n ++ r) = some (n, r) := by
  unfold IsScalar at hv
  by_cases h1 : n ≤ 0x7F
  · rw [enc1 h1]; simp only [List.singleton_append, decodeStep]; rw [ite_eq_left h1]
  by_cases h2 : n ≤ 0x7FF
  · rw [enc2 (by omega) h2]
    simp only [List.cons_append, List.nil_append, decodeStep]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [ite_eq_left (by omega)]
    have : (0xC0 + n / 64 - 0xC0) * 64 + (0x80 + n % 64 - 0x80) = n := by omega
    rw [this]
  by_cases h3 : n ≤ 0xFFFF
  · rw [enc3 (by omega) h3]
    simp only [List.cons_append, List.nil_append, decodeStep]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [ite_eq_left (by refine ⟨?_, by omega, by omega⟩; unfold Mid3; omega)]
    have : (0xE0 + n / 4096 - 0xE0) * 4096 + (0x80 + n / 64 % 64 - 0x80) * 64 +
        (0x80 + n % 64 - 0x80) = n := by omega
    rw [this]
  · rw [enc4 (by omega)]
    simp only [List.cons_append, List.nil_append, decodeStep]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [ite_eq_left (by refine ⟨?_, by omega, by omega, by omega⟩; unfold Mid4; omega)]
    have : (0xF0 + n / 262144 - 0xF0) * 262144 + (0x80 + n / 4096 % 64 - 0x80) * 4096 +
        (0x80 + n / 64 % 64 - 0x80) * 64 + (0x80 + n % 64 - 0x80) = n := by omega
    rw [this]

/-- 復号した 1 文字は、スカラー値で、その符号化と残りに戻る。 -/
theorem decodeStep_sound {bs : List Nat} {n : Nat} {r : List Nat}
    (h : decodeStep bs = some (n, r)) : IsScalar n ∧ bs = encodeScalar n ++ r := by
  cases bs with
  | nil => simp [decodeStep] at h
  | cons b1 t =>
    simp only [decodeStep] at h
    by_cases c1 : b1 ≤ 0x7F
    · rw [ite_eq_left c1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨Or.inl (by omega), ?_⟩
      rw [enc1 c1]; rfl
    rw [ite_eq_right c1] at h
    by_cases c2 : 0xC2 ≤ b1 ∧ b1 ≤ 0xDF
    · rw [ite_eq_left c2] at h
      cases t with
      | nil => simp at h
      | cons b2 t' =>
        dsimp only at h
        by_cases d : 0x80 ≤ b2 ∧ b2 ≤ 0xBF
        · rw [ite_eq_left d] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨Or.inl (by omega), ?_⟩
          rw [enc2 (by omega) (by omega)]
          have e1 : 0xC0 + ((b1 - 0xC0) * 64 + (b2 - 0x80)) / 64 = b1 := by omega
          have e2 : 0x80 + ((b1 - 0xC0) * 64 + (b2 - 0x80)) % 64 = b2 := by omega
          rw [e1, e2]; rfl
        · rw [ite_eq_right d] at h; simp at h
    rw [ite_eq_right c2] at h
    by_cases c3 : 0xE0 ≤ b1 ∧ b1 ≤ 0xEF
    · rw [ite_eq_left c3] at h
      cases t with
      | nil => simp at h
      | cons b2 t1 =>
        cases t1 with
        | nil => simp at h
        | cons b3 t' =>
          dsimp only at h
          split at h
          · rename_i d
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have d1 : Mid3 _ _ := d.1
            have d2 := d.2
            have hv : ((b1 - 0xE0) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) < 0xD800 ∨
                (0xDFFF < ((b1 - 0xE0) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) ∧
                  ((b1 - 0xE0) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) < 0x110000) := by
              omega
            refine ⟨hv, ?_⟩
            have hr : 0x7FF < (b1 - 0xE0) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) := by
              omega
            rw [enc3 hr (by omega)]
            have e1 : 0xE0 + ((b1 - 0xE0) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) / 4096 = b1 := by
              omega
            have e2 : 0x80 + ((b1 - 0xE0) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) / 64 % 64 = b2 := by
              omega
            have e3 : 0x80 + ((b1 - 0xE0) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) % 64 = b3 := by
              omega
            rw [e1, e2, e3]; rfl
          · simp at h
    rw [ite_eq_right c3] at h
    by_cases c4 : 0xF0 ≤ b1 ∧ b1 ≤ 0xF4
    · rw [ite_eq_left c4] at h
      cases t with
      | nil => simp at h
      | cons b2 t1 =>
        cases t1 with
        | nil => simp at h
        | cons b3 t2 =>
          cases t2 with
          | nil => simp at h
          | cons b4 t' =>
            dsimp only at h
            split at h
            · rename_i d
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have d1 := d.1
              have d2 := d.2
              have hv : IsScalar ((b1 - 0xF0) * 262144 + (b2 - 0x80) * 4096 + (b3 - 0x80) * 64 +
                  (b4 - 0x80)) := by
                unfold IsScalar; right; omega
              refine ⟨hv, ?_⟩
              have hr : 0xFFFF < (b1 - 0xF0) * 262144 + (b2 - 0x80) * 4096 + (b3 - 0x80) * 64 +
                  (b4 - 0x80) := by omega
              rw [enc4 hr]
              have e1 : 0xF0 + ((b1 - 0xF0) * 262144 + (b2 - 0x80) * 4096 + (b3 - 0x80) * 64 +
                  (b4 - 0x80)) / 262144 = b1 := by omega
              have e2 : 0x80 + ((b1 - 0xF0) * 262144 + (b2 - 0x80) * 4096 + (b3 - 0x80) * 64 +
                  (b4 - 0x80)) / 4096 % 64 = b2 := by omega
              have e3 : 0x80 + ((b1 - 0xF0) * 262144 + (b2 - 0x80) * 4096 + (b3 - 0x80) * 64 +
                  (b4 - 0x80)) / 64 % 64 = b3 := by omega
              have e4 : 0x80 + ((b1 - 0xF0) * 262144 + (b2 - 0x80) * 4096 + (b3 - 0x80) * 64 +
                  (b4 - 0x80)) % 64 = b4 := by omega
              rw [e1, e2, e3, e4]; rfl
            · simp at h
    rw [ite_eq_right c4] at h
    simp at h

/-! ### バイト列の全体 -/

theorem encodeScalar_ne_nil (n : Nat) : encodeScalar n ≠ [] := by
  unfold encodeScalar
  split <;> (try split) <;> (try split) <;> simp

theorem encodeScalar_length_pos (n : Nat) : 0 < (encodeScalar n).length :=
  Nat.pos_of_ne_zero (fun h => encodeScalar_ne_nil n (List.eq_nil_of_length_eq_zero h))

theorem flatMap_eq_nil {ns : List Nat} (h : ns.flatMap encodeScalar = []) : ns = [] := by
  cases ns with
  | nil => rfl
  | cons n t =>
    exfalso
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at h
    exact encodeScalar_ne_nil n h.1

/-- 復号と符号化：十分な燃料があれば、復号が成功することは、コードポイントの列がすべてスカラー値で、
バイト列がその符号化であることと同値である。 -/
theorem decodeCP_iff : ∀ (k : Nat) (bs ns : List Nat), bs.length ≤ k →
    (decodeCP k bs = some ns ↔ (∀ n ∈ ns, IsScalar n) ∧ ns.flatMap encodeScalar = bs) := by
  intro k
  induction k with
  | zero =>
    intro bs ns hl
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp only [decodeCP, Option.some.injEq]
    constructor
    · rintro rfl; simp
    · rintro ⟨_, h⟩; exact (flatMap_eq_nil h).symm
  | succ k ih =>
    intro bs ns hl
    cases bs with
    | nil =>
      simp only [decodeCP, Option.some.injEq]
      constructor
      · rintro rfl; simp
      · rintro ⟨_, h⟩; exact (flatMap_eq_nil h).symm
    | cons b t =>
      have hd : decodeCP (k + 1) (b :: t) = (match decodeStep (b :: t) with
          | some (c, r) => (decodeCP k r).map (c :: ·)
          | none => none) := rfl
      rw [hd]
      constructor
      · intro h
        cases hs : decodeStep (b :: t) with
        | none => rw [hs] at h; simp at h
        | some cr =>
          obtain ⟨c, r⟩ := cr
          rw [hs] at h
          dsimp only at h
          obtain ⟨hsc, hbs⟩ := decodeStep_sound hs
          have hlen : r.length ≤ k := by
            have := congrArg List.length hbs
            have := encodeScalar_length_pos c
            simp only [List.length_cons, List.length_append] at *
            omega
          cases hr : decodeCP k r with
          | none => rw [hr] at h; simp at h
          | some ns' =>
            rw [hr] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨hv, he⟩ := (ih r ns' hlen).mp hr
            refine ⟨?_, ?_⟩
            · intro n hn
              rcases List.mem_cons.mp hn with rfl | hn'
              · exact hsc
              · exact hv n hn'
            · rw [List.flatMap_cons, he]; exact hbs.symm
      · rintro ⟨hv, he⟩
        cases ns with
        | nil => simp at he
        | cons c ns' =>
          rw [List.flatMap_cons] at he
          have hc : IsScalar c := hv c (List.mem_cons_self ..)
          have hs : decodeStep (b :: t) = some (c, ns'.flatMap encodeScalar) := by
            rw [← he]; exact decodeStep_encode hc _
          rw [hs]
          have hlen : (ns'.flatMap encodeScalar).length ≤ k := by
            have := congrArg List.length he
            have := encodeScalar_length_pos c
            simp only [List.length_cons, List.length_append] at *
            omega
          have := (ih _ ns' hlen).mpr ⟨fun n hn => hv n (List.mem_cons_of_mem _ hn), rfl⟩
          dsimp only
          rw [this]; rfl

/-! ### 文字の列との対応 -/

theorem encodeChars_eq (cs : List Char) : encodeChars cs = (cs.map Char.toNat).flatMap encodeScalar := by
  induction cs with
  | nil => rfl
  | cons c t ih => simp [encodeChars, ih]

theorem toNat_ofNat_scalar {n : Nat} (h : IsScalar n) : (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := h
  simp [Char.ofNat, hv, Char.ofNatAux, Char.toNat]

theorem isScalar_toNat (c : Char) : IsScalar c.toNat := c.valid

/-- 復号が成功することは、結果の文字の列を符号化するとバイト列に戻ることと、同値である。 -/
theorem decodeUtf8_iff (bs : List Nat) (cs : List Char) :
    decodeUtf8 bs = some cs ↔ encodeChars cs = bs := by
  unfold decodeUtf8
  constructor
  · intro h
    cases hd : decodeCP bs.length bs with
    | none => rw [hd] at h; simp at h
    | some ns =>
      rw [hd] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨hv, he⟩ := (decodeCP_iff bs.length bs ns (Nat.le_refl _)).mp hd
      rw [encodeChars_eq]
      have : (ns.map Char.ofNat).map Char.toNat = ns := by
        rw [List.map_map]
        have : ∀ n ∈ ns, (Char.toNat ∘ Char.ofNat) n = n := fun n hn => toNat_ofNat_scalar (hv n hn)
        exact (List.map_congr_left this).trans (List.map_id ns)
      rw [this]; exact he
  · intro h
    have hv : ∀ n ∈ cs.map Char.toNat, IsScalar n := by
      intro n hn
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hn
      exact isScalar_toNat c
    have hd := (decodeCP_iff bs.length bs (cs.map Char.toNat) (Nat.le_refl _)).mpr
      ⟨hv, by rw [← encodeChars_eq]; exact h⟩
    rw [hd]
    simp only [Option.map_some, Option.some.injEq]
    rw [List.map_map]
    have : (Char.ofNat ∘ Char.toNat) = id := funext Char.ofNat_toNat
    rw [this, List.map_id]

/-- 有効でないバイト列は、復号に失敗し、有効なバイト列は、復号に成功する。 -/
theorem decodeUtf8_none_iff (bs : List Nat) : decodeUtf8 bs = none ↔ ¬ ValidUtf8 bs := by
  constructor
  · intro h ⟨cs, hcs⟩
    have := (decodeUtf8_iff bs cs).mpr hcs
    rw [h] at this; cases this
  · intro h
    cases hd : decodeUtf8 bs with
    | none => rfl
    | some cs => exact absurd ⟨cs, (decodeUtf8_iff bs cs).mp hd⟩ h

/-! ### 例：仕様の例のバイト列 -/

example : decodeUtf8 [0xE3, 0x81, 0x82] = some ['あ'] := by decide
example : decodeUtf8 [0xF4, 0x8F, 0xBF, 0xBF] = some [Char.ofNat 0x10FFFF] := by decide
example : decodeUtf8 [0xED, 0x9F, 0xBF] = some [Char.ofNat 0xD7FF] := by decide
example : decodeUtf8 [0xEF, 0xBB, 0xBF] = some [Char.ofNat 0xFEFF] := by decide
-- 無効：先頭にできないバイト、続きバイトだけ、過長、サロゲート、範囲外、途中で切れた列
example : decodeUtf8 [0xFF] = none := by decide
example : decodeUtf8 [0x80] = none := by decide
example : decodeUtf8 [0xC0, 0x80] = none := by decide
example : decodeUtf8 [0xC1, 0xBF] = none := by decide
example : decodeUtf8 [0xE0, 0x80, 0x80] = none := by decide
example : decodeUtf8 [0xF0, 0x80, 0x80, 0x80] = none := by decide
example : decodeUtf8 [0xED, 0xA0, 0x80] = none := by decide
example : decodeUtf8 [0xED, 0xBF, 0xBF] = none := by decide
example : decodeUtf8 [0xF4, 0x90, 0x80, 0x80] = none := by decide
example : decodeUtf8 [0xF5, 0x80, 0x80, 0x80] = none := by decide
example : decodeUtf8 [0xE3, 0x81] = none := by decide
example : decodeUtf8 [0xE3, 0x81, 0x41] = none := by decide
example : decodeUtf8 [0xF0, 0x9F, 0x98] = none := by decide

end Natsuzora
