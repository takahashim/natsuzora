/-! 文字の分類と予約語（`bnf.md` の (2)〜(5)、`spec.md` §2.1、§2.2、§4.3）。

`isWs`、`isAlpha`、`isIdChar` は計算できる形、`IsWsChar`、`IsAlphaChar`、`IsIdCharP` は命題の形で、
どちらも同じ分類を書く（一致は `PrimSpec.lean` の `isWs_iff` などで示す）。 -/

namespace Natsuzora

def isHSpace (c : Char) : Bool := c == ' ' || c == '\t'

/-- §2.2 の予約語。 -/
def reserved : List String :=
  ["if", "unless", "else", "each", "as", "in", "of", "unsecure", "true", "false", "null", "include"]

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

def isAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

def isIdChar (c : Char) : Bool := isAlpha c || ('0' ≤ c && c ≤ '9') || c == '_'

/-- `WS ::= " " | "\t" | "\r" | "\n"` の 1 文字。 -/
def IsWsChar (c : Char) : Prop := c = ' ' ∨ c = '\t' ∨ c = '\r' ∨ c = '\n'

/-- `IDENT_START ::= "A".."Z" | "a".."z"`。 -/
def IsAlphaChar (c : Char) : Prop := ('A' ≤ c ∧ c ≤ 'Z') ∨ ('a' ≤ c ∧ c ≤ 'z')

/-- `IDENT_CONT ::= IDENT_START | "0".."9" | "_"`。 -/
def IsIdCharP (c : Char) : Prop := IsAlphaChar c ∨ ('0' ≤ c ∧ c ≤ '9') ∨ c = '_'

end Natsuzora
