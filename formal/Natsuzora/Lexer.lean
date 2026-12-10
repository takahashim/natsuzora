import Natsuzora.Error

/-! 字句と空白制御（spec.md §2、§4.3、§4.5.4）。

字句解析はテキストとタグに分ける。タグは最初の `]}` までで、その内側の字句は
構文解析（`Parser.lean`）が読む。コメントは本文を読まず、最初の `]}` で終わる（§4.5.4）。 -/

namespace Natsuzora

/-- 字句の結果。`inner` は、タグの両端の `-`（trim 指定）を除いた内側。 -/
inductive Tok where
  | text (s : String)
  | tag (ltrim rtrim : Bool) (inner : List Char)
  deriving Repr, DecidableEq

inductive LexResult where
  | ok (toks : List Tok)
  | error (e : Error)

private def flush (acc : List Char) (out : List Tok) : List Tok :=
  if acc.isEmpty then out else .text (String.ofList acc.reverse) :: out

/-- `{[` の直後から最初の `]}` までを読む。`]}` がなければ `none`。 -/
def scanTag : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | ']' :: '}' :: rest, acc => some (acc.reverse, rest)
  | c :: rest, acc => scanTag rest (c :: acc)

/-- タグの本文から、左 trim（先頭の `-`）と右 trim（末尾の `-`）を外す。 -/
def splitTrim (body : List Char) : Bool × Bool × List Char :=
  let (l, b1) := match body with
    | '-' :: r => (true, r)
    | _ => (false, body)
  match b1.getLast? with
  | some '-' => (l, true, b1.dropLast)
  | _ => (l, false, b1)

/-- 字句解析。`fuel` は入力の長さ + 1 あれば足りる（1歩ごとに1文字以上進む）。 -/
def lex : Nat → List Char → List Char → List Tok → LexResult
  | 0, _, _, _ => .error .parse
  | n + 1, cs, acc, out =>
    match cs with
    | [] => .ok (flush acc out).reverse
    | '{' :: '[' :: '{' :: ']' :: '}' :: rest => lex n rest ('[' :: '{' :: acc) out
    | '{' :: '[' :: rest =>
      match scanTag rest [] with
      | none => .error .parse
      | some (body, rest') =>
        let (l, r, inner) := splitTrim body
        lex n rest' [] (.tag l r inner :: flush acc out)
    | c :: rest => lex n rest (c :: acc) out

def tokenize (source : String) : LexResult :=
  let cs := source.toList
  lex (cs.length + 1) cs [] []

/-! ### 空白制御（§4.3） -/

def isHSpace (c : Char) : Bool := c == ' ' || c == '\t'

/-- 左 trim：テキストの末尾の、最後の改行（`\n` または `\r`）より後ろが
スペースとタブだけなら、その部分を削除する。改行がなければ全体が対象。 -/
def trimTrailingL (l : List Char) : List Char :=
  let rev := l.reverse
  let isBreak := fun c : Char => c == '\n' || c == '\r'
  let tail := rev.takeWhile (fun c => !isBreak c)
  if tail.all isHSpace then (rev.dropWhile (fun c => !isBreak c)).reverse else l

/-- 右 trim：テキストの先頭のスペースとタブを読み飛ばし、次が改行
（`\n`、`\r\n`、`\r`）ならその改行までを削除する。読み飛ばして終われば空文字。 -/
def trimLeadingL (l : List Char) : List Char :=
  match l.dropWhile isHSpace with
  | [] => []
  | '\n' :: r => r
  | '\r' :: '\n' :: r => r
  | '\r' :: r => r
  | _ => l

def trimTrailing (s : String) : String := String.ofList (trimTrailingL s.toList)

def trimLeading (s : String) : String := String.ofList (trimLeadingL s.toList)

/-- trim を適用したあとの要素。コメントは捨てられている。 -/
inductive Item where
  | text (s : String)
  | tag (inner : List Char)

structure TrimState where
  /-- 新しいものが先頭。 -/
  out : List Item := []
  /-- 右 trim が指定され、次のテキストに適用する。テキストが現れるまで持ち越す。 -/
  strip : Bool := false

/-- 出力した要素のうち、最後のテキストに `f` を適用する。間にタグがあっても越える。 -/
def modifyLastText (f : String → String) : List Item → List Item
  | [] => []
  | .text s :: rest => .text (f s) :: rest
  | it :: rest => it :: modifyLastText f rest

def TrimState.step (st : TrimState) : Tok → TrimState
  | .text s =>
    let s' := if st.strip then trimLeading s else s
    { out := if s'.isEmpty then st.out else .text s' :: st.out, strip := false }
  | .tag l r inner =>
    let out := if l then modifyLastText trimTrailing st.out else st.out
    let isComment := inner.head? == some '%'
    { out := if isComment then out else .tag inner :: out, strip := r || st.strip }

def applyTrim (toks : List Tok) : List Item :=
  (toks.foldl TrimState.step {}).out.reverse

end Natsuzora
