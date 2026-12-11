import Natsuzora.Spec.ContractTypes

/-! Natsuzora Contract の字句規則（`spec/contract-bnf.md`、「字句規則」）。

`Lexes cs ts`：文字の列 `cs` が、トークンの列 `ts` に分かれる。同じ位置で、トークンは、最長のものを取る
（識別子は、続く英数字とアンダースコアを含み、`->` は `-` に優先する）。 -/

namespace Natsuzora.Contract

def IsUpper (c : Char) : Prop := 'A' ≤ c ∧ c ≤ 'Z'
def IsLower (c : Char) : Prop := 'a' ≤ c ∧ c ≤ 'z'
def IsIdChar (c : Char) : Prop := IsUpper c ∨ IsLower c ∨ ('0' ≤ c ∧ c ≤ '9') ∨ c = '_'

/-- 文字 1 つのトークン。 -/
inductive Punct : Char → Tok → Prop where
  | colon : Punct ':' .colon
  | lbrace : Punct '{' .lbrace
  | rbrace : Punct '}' .rbrace
  | lbracket : Punct '[' .lbracket
  | rbracket : Punct ']' .rbracket
  | question : Punct '?' .question
  | excl : Punct '!' .excl
  | plus : Punct '+' .plus
  | star : Punct '*' .star

inductive Lexes : List Char → List Tok → Prop where
  | nil : Lexes [] []
  /-- スペース、タブ、CR は読み飛ばす。 -/
  | skip (c : Char) (cs : List Char) (ts : List Tok) :
      (c = ' ' ∨ c = '\t' ∨ c = '\r') → Lexes cs ts → Lexes (c :: cs) ts
  | newline (cs : List Char) (ts : List Tok) :
      Lexes cs ts → Lexes ('\n' :: cs) (.newline :: ts)
  /-- コメント：`#` から行末の手前まで。 -/
  | comment (body rest : List Char) (ts : List Tok) :
      (∀ c ∈ body, c ≠ '\n') → (rest = [] ∨ ∃ r, rest = '\n' :: r) →
      Lexes rest ts → Lexes ('#' :: body ++ rest) (.comment :: ts)
  | punct (c : Char) (t : Tok) (cs : List Char) (ts : List Tok) :
      Punct c t → Lexes cs ts → Lexes (c :: cs) (t :: ts)
  | arrow (cs : List Char) (ts : List Tok) :
      Lexes cs ts → Lexes ('-' :: '>' :: cs) (.arrow :: ts)
  | minus (cs : List Char) (ts : List Tok) :
      (∀ r, cs ≠ '>' :: r) → Lexes cs ts → Lexes ('-' :: cs) (.minus :: ts)
  /-- 型名：大文字で始まる。 -/
  | typeName (c : Char) (w rest : List Char) (ts : List Tok) :
      IsUpper c → (∀ d ∈ w, IsIdChar d) → (∀ d r, rest = d :: r → ¬ IsIdChar d) →
      Lexes rest ts → Lexes (c :: w ++ rest) (.typeName (String.ofList (c :: w)) :: ts)
  /-- 識別子：小文字で始まる。 -/
  | ident (c : Char) (w rest : List Char) (ts : List Tok) :
      IsLower c → (∀ d ∈ w, IsIdChar d) → (∀ d r, rest = d :: r → ¬ IsIdChar d) →
      Lexes rest ts → Lexes (c :: w ++ rest) (.ident (String.ofList (c :: w)) :: ts)

end Natsuzora.Contract
