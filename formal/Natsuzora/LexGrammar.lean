import Natsuzora.Lexer

/-! 字句解析の文法（`spec/bnf.md` の (8)、(9)、2.8、2.9）。

字句解析の入力は、トークンの列を文字列に戻した（`unlex`）ものに限る。
`WFToks` は、`bnf.md` の字句規則に合うトークンの列である。

- テキスト（`TEXT`）は空でなく、`{[` は、デリミタエスケープ `{[{]}`（2.9）としてだけ現れる。
- タグ（`TAG_OPEN`、`TAG_CLOSE`、(9)）は、最初の `]}` で終わる（2.8）。本体の両端の `-` は trim の
  指定で、本体が `{` 1 文字だけのものは、デリミタエスケープである。
- テキストは、最長一致なので、テキストが 2 つ続くことはない。

`tokenize src = ok toks ↔ WFToks toks ∧ unlex toks = src` を、`Proofs` で示す。 -/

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

/-- 1 つのトークンが、字句規則に合う。 -/
def TokOk : Tok → Prop
  | .text s => s.toList ≠ []
  | .tag l r inner =>
    NoClose (tagBody l r inner) ∧ splitTrim (tagBody l r inner) = (l, r, inner) ∧
    tagBody l r inner ≠ ['{']

/-- トークンの列が、字句規則に合う。テキストが 2 つ続かない（最長一致）。 -/
def WFToks : List Tok → Prop
  | [] => True
  | [t] => TokOk t
  | t1 :: t2 :: r => TokOk t1 ∧ ¬(t1.isText = true ∧ t2.isText = true) ∧ WFToks (t2 :: r)

end Natsuzora
