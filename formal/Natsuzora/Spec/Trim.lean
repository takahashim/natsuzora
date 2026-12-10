import Natsuzora.Spec.Types
import Natsuzora.Spec.Chars

/-! 空白制御（`spec.md` §4.3）。削る部分（`RightTrimSpec`、`LeftTrimSpec`）と、2 つの走査
（右 trim は左から右へ、左 trim は右から左へ）を、関係で書く。 -/

namespace Natsuzora

/-- 右 trim（§4.3.2）：先頭のスペースとタブを読み飛ばし、次が改行（`\n`、`\r\n`、`\r`）なら、その改行までを
削る。読み飛ばして終われば、空になる。改行でなければ、何も削らない。 -/
inductive RightTrimSpec : List Char → List Char → Prop where
  | blank (hs : List Char) : (∀ c ∈ hs, isHSpace c = true) → RightTrimSpec hs []
  | lf (hs r : List Char) : (∀ c ∈ hs, isHSpace c = true) → RightTrimSpec (hs ++ '\n' :: r) r
  | crlf (hs r : List Char) : (∀ c ∈ hs, isHSpace c = true) →
      RightTrimSpec (hs ++ '\r' :: '\n' :: r) r
  | cr (hs r : List Char) : (∀ c ∈ hs, isHSpace c = true) → r.head? ≠ some '\n' →
      RightTrimSpec (hs ++ '\r' :: r) r
  | keep (hs r : List Char) (c : Char) : (∀ c ∈ hs, isHSpace c = true) → isHSpace c = false →
      c ≠ '\n' → c ≠ '\r' → RightTrimSpec (hs ++ c :: r) (hs ++ c :: r)

/-- 左 trim（§4.3.1）：最後の改行（`\n` か `\r`）より後ろがスペースとタブだけなら、その部分を削る。
空白以外があれば、何も削らない。改行がなければ、全体が「最後の行」である。 -/
inductive LeftTrimSpec : List Char → List Char → Prop where
  | blank (pre tl : List Char) :
      (pre = [] ∨ ∃ pre' b, pre = pre' ++ [b] ∧ (b = '\n' ∨ b = '\r')) →
      (∀ c ∈ tl, c ≠ '\n' ∧ c ≠ '\r') → (∀ c ∈ tl, isHSpace c = true) →
      LeftTrimSpec (pre ++ tl) pre
  | keep (pre tl : List Char) :
      (pre = [] ∨ ∃ pre' b, pre = pre' ++ [b] ∧ (b = '\n' ∨ b = '\r')) →
      (∀ c ∈ tl, c ≠ '\n' ∧ c ≠ '\r') → (∃ c ∈ tl, isHSpace c = false) →
      LeftTrimSpec (pre ++ tl) (pre ++ tl)

/-- 右 trim の走査を終えたトークン。テキストは、右 trim を済ませてある（空になることもある）。
左 trim の指定は、タグのまま残す。 -/
inductive RTok where
  | text (s : String)
  | tag (l : Bool) (inner : List Char)

/-- コメント（内側が `%` で始まるタグ）。コメントは項目にならない（§4.5.4）。 -/
def IsCommentTag (inner : List Char) : Prop := inner.head? = some '%'

/-- 右 trim の走査（左から右へ、§4.3.2、§4.3.3）。最初の引数は、「`-]}` の指定が、まだテキストに適用されずに
残っている」。タグ（コメントを含む）をまたいで持ち越され、次のテキストが現れると、そのテキストに適用されて消える。 -/
inductive RightScan : Bool → List Tok → List RTok → Prop where
  | nil (strip : Bool) : RightScan strip [] []
  /-- 指定がなければ、テキストはそのまま。 -/
  | text_plain (s : String) (rest : List Tok) (out : List RTok) :
      RightScan false rest out → RightScan false (.text s :: rest) (.text s :: out)
  /-- 指定があれば、テキストの先頭の空白と改行 1 つを削る（`RightTrimSpec`）。空になることもある。 -/
  | text_strip (s : String) (t : List Char) (rest : List Tok) (out : List RTok) :
      RightTrimSpec s.toList t → RightScan false rest out →
      RightScan true (.text s :: rest) (.text (String.ofList t) :: out)
  /-- タグの `-]}` は、指定を立てる。左 trim の指定（`{[-`）は、タグのまま残す。 -/
  | tag (strip l r : Bool) (inner : List Char) (rest : List Tok) (out : List RTok) :
      RightScan (strip || r) rest out → RightScan strip (.tag l r inner :: rest) (.tag l inner :: out)

/-- 左 trim の走査（右から左へ、§4.3.1、§4.3.3）。入力は、右端が先頭の列。最初の引数は、「手前の、出力される
テキストに左 trim を行う指定が、右にある」。結果は、右端が先頭の項目の列。

- タグの `{[-` は、指定を立てる。コメントは項目にならない。
- 右 trim で空になったテキストは、出力されない（項目にならず、指定もそのまま残って、さらに手前のテキストに効く）。
- 空でないテキストは、指定があれば、左 trim（`LeftTrimSpec`）を受けて、指定を消す。左 trim で空になっても、
  項目として残る。 -/
inductive LeftScan : Bool → List RTok → List Item → Prop where
  | nil (p : Bool) : LeftScan p [] []
  | tag_comment (p l : Bool) (inner : List Char) (rest : List RTok) (out : List Item) :
      IsCommentTag inner → LeftScan (p || l) rest out → LeftScan p (.tag l inner :: rest) out
  | tag_item (p l : Bool) (inner : List Char) (rest : List RTok) (out : List Item) :
      ¬ IsCommentTag inner → LeftScan (p || l) rest out →
      LeftScan p (.tag l inner :: rest) (Item.tag inner :: out)
  | text_empty (p : Bool) (rest : List RTok) (out : List Item) :
      LeftScan p rest out → LeftScan p (.text "" :: rest) out
  | text_plain (s : String) (rest : List RTok) (out : List Item) :
      s ≠ "" → LeftScan false rest out → LeftScan false (.text s :: rest) (Item.text s :: out)
  | text_trim (s : String) (t : List Char) (rest : List RTok) (out : List Item) :
      s ≠ "" → LeftTrimSpec s.toList t → LeftScan false rest out →
      LeftScan true (.text s :: rest) (Item.text (String.ofList t) :: out)

/-- trim の仕様：右 trim の走査のあと、左 trim の走査を行う。 -/
def TrimRel (toks : List Tok) (items : List Item) : Prop :=
  ∃ (rt : List RTok) (rev : List Item),
    RightScan false toks rt ∧ LeftScan false rt.reverse rev ∧ items = rev.reverse

end Natsuzora
