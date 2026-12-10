import Natsuzora.Spec.Lex
import Natsuzora.Lexer

/-! 字句解析の文法（`spec/bnf.md` の (8)、(9)、2.8、2.9）。

字句解析の入力は、トークンの列を文字列に戻した（`unlex`）ものに限る。
`WFToksF` は、`bnf.md` の字句規則に合うトークンの列である。

- テキスト（`TEXT`）は空でなく、`{[` は、デリミタエスケープ `{[{]}`（2.9）としてだけ現れる。
- タグ（`TAG_OPEN`、`TAG_CLOSE`、(9)）は、最初の `]}` で終わる（2.8）。本体の両端の `-` は trim の
  指定で、本体が `{` 1 文字だけのものは、デリミタエスケープである。
- テキストは、最長一致なので、テキストが 2 つ続くことはない。

`tokenize src = ok toks ↔ WFToksF toks ∧ unlex toks = src` を、`Proofs` で示す。 -/

namespace Natsuzora

/-- 1 つのトークンが、字句規則に合う。 -/
def TokOkF : Tok → Prop
  | .text s => s.toList ≠ []
  | .tag l r inner =>
    NoClose (tagBody l r inner) ∧ splitTrim (tagBody l r inner) = (l, r, inner) ∧
    tagBody l r inner ≠ ['{']

/-- トークンの列が、字句規則に合う。テキストが 2 つ続かない（最長一致）。 -/
def WFToksF : List Tok → Prop
  | [] => True
  | [t] => TokOkF t
  | t1 :: t2 :: r => TokOkF t1 ∧ ¬(t1.isText = true ∧ t2.isText = true) ∧ WFToksF (t2 :: r)

end Natsuzora
