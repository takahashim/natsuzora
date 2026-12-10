/-! UTF-8 の復号（RFC 3629 の表 3-7）。証明を含まない。`Utf8.lean` が、復号と `Spec/Utf8.lean` の符号化の一致を示す。 -/

namespace Natsuzora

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

end Natsuzora
