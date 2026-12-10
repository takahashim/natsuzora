/-! UTF-8 の仕様（`spec/spec.md` 2.0、RFC 3629 §3 の表）。1 文字の符号化と、有効なバイト列。 -/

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

end Natsuzora
