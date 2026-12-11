/-! Natsuzora Contract の字句解析（`spec/contract-bnf.md`、「字句規則」）。 -/

namespace Natsuzora.Contract

inductive Tok where
  | arrow | colon | lbrace | rbrace | lbracket | rbracket | question | excl
  | plus | minus | star | comment | newline
  | typeName (s : String)
  | ident (s : String)
  deriving DecidableEq

def isUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'
def isLower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
def isIdChar (c : Char) : Bool := isUpper c || isLower c || ('0' ≤ c && c ≤ '9') || c == '_'

/-- `fuel` は、文字の数以上あれば足りる（1 歩ごとに 1 文字以上進む）。 -/
def lexGo : Nat → List Char → Option (List Tok)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, c :: cs =>
    if c == ' ' || c == '\t' || c == '\r' then lexGo n cs
    else if c == '\n' then (Tok.newline :: ·) <$> lexGo n cs
    else if c == '#' then (Tok.comment :: ·) <$> lexGo n (cs.dropWhile (· != '\n'))
    else if c == ':' then (Tok.colon :: ·) <$> lexGo n cs
    else if c == '{' then (Tok.lbrace :: ·) <$> lexGo n cs
    else if c == '}' then (Tok.rbrace :: ·) <$> lexGo n cs
    else if c == '[' then (Tok.lbracket :: ·) <$> lexGo n cs
    else if c == ']' then (Tok.rbracket :: ·) <$> lexGo n cs
    else if c == '?' then (Tok.question :: ·) <$> lexGo n cs
    else if c == '!' then (Tok.excl :: ·) <$> lexGo n cs
    else if c == '+' then (Tok.plus :: ·) <$> lexGo n cs
    else if c == '*' then (Tok.star :: ·) <$> lexGo n cs
    else if c == '-' then
      match cs with
      | '>' :: r => (Tok.arrow :: ·) <$> lexGo n r
      | _ => (Tok.minus :: ·) <$> lexGo n cs
    else if isUpper c then
      let (w, r) := cs.span isIdChar
      (Tok.typeName (String.ofList (c :: w)) :: ·) <$> lexGo n r
    else if isLower c then
      let (w, r) := cs.span isIdChar
      (Tok.ident (String.ofList (c :: w)) :: ·) <$> lexGo n r
    else none

/-- 字句解析。許されない文字があれば `none`（パースエラー）。 -/
def lex (cs : List Char) : Option (List Tok) := lexGo cs.length cs

end Natsuzora.Contract
