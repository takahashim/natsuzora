import Natsuzora.Spec.Types

/-! 字句規則（`bnf.md` の (8)、(9)、2.8、2.9、`spec.md` §2.3、§4.5.4）。

入力は、トークンの列を文字列に戻した（`unlex`）ものに限る。`WFToksI` は、字句規則に合うトークンの列である。 -/

namespace Natsuzora

/-- テキストの文字を、元の入力の形に戻す：`{[` をデリミタエスケープ `{[{]}` に直す。 -/
def encText : List Char → List Char
  | '{' :: '[' :: r => '{' :: '[' :: '{' :: ']' :: '}' :: encText r
  | c :: r => c :: encText r
  | [] => []

/-- タグの本文：左 trim の `-`、内側、右 trim の `-`。 -/
def tagBody (l r : Bool) (inner : List Char) : List Char :=
  (if l then ['-'] else []) ++ inner ++ (if r then ['-'] else [])

/-- トークンを、元の入力の形に戻す。 -/
def unlexTok : Tok → List Char
  | .text s => encText s.toList
  | .tag l r inner => '{' :: '[' :: (tagBody l r inner ++ [']', '}'])

def unlex (toks : List Tok) : List Char := (toks.map unlexTok).flatten

/-- 本文の中に `]}` はない（タグは最初の `]}` で終わる）。 -/
def NoClose (body : List Char) : Prop := ∀ p q, body ≠ p ++ ']' :: '}' :: q

def Tok.isText : Tok → Bool
  | .text _ => true
  | .tag .. => false

/-- 先頭の `-`：あれば 1 つ取り除く。 -/
inductive DashLeft : List Char → Bool → List Char → Prop where
  | dash (r : List Char) : DashLeft ('-' :: r) true r
  | plain (b : List Char) : (∀ r, b ≠ '-' :: r) → DashLeft b false b

/-- 末尾の `-`：あれば 1 つ取り除く。 -/
inductive DashRight : List Char → Bool → List Char → Prop where
  | dash (r : List Char) : DashRight (r ++ ['-']) true r
  | plain (b : List Char) : (∀ r, b ≠ r ++ ['-']) → DashRight b false b

/-- タグ本体の両端の `-`（空白制御、bnf.md）の切り分け：先頭、続けて残りの末尾。 -/
def SplitSpec (body : List Char) (l r : Bool) (inner : List Char) : Prop :=
  ∃ b1, DashLeft body l b1 ∧ DashRight b1 r inner

/-- 1 つのトークンが、字句規則に合う（タグ本体の `-` の切り分けは `SplitSpec`）。 -/
def TokOkI : Tok → Prop
  | .text s => s.toList ≠ []
  | .tag l r inner =>
    NoClose (tagBody l r inner) ∧ SplitSpec (tagBody l r inner) l r inner ∧
    tagBody l r inner ≠ ['{']

def WFToksI : List Tok → Prop
  | [] => True
  | [t] => TokOkI t
  | t1 :: t2 :: r => TokOkI t1 ∧ ¬(t1.isText = true ∧ t2.isText = true) ∧ WFToksI (t2 :: r)

end Natsuzora
