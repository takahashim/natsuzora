import Natsuzora.Lexer

/-! 構文解析（`spec/bnf.md`、spec.md §4.2、§4.4〜§4.5、§2.2）。

タグの内側を bnf.md の規則に従って読み、ブロックの対応を取って木にする。
`include`（§4.5.5）の名前は `NAME ::= "/" IDENT ("/" IDENT)*`、引数は `IDENT WS? "=" WS? PATH`。 -/

namespace Natsuzora

abbrev Path := List String

inductive Modifier where
  | none | nullable | required
  deriving Repr, DecidableEq

inductive Tag where
  | var (p : Path) (m : Modifier)
  | unsecure (p : Path)
  | ifOpen (p : Path)
  | elseTag
  | ifClose
  | unlessOpen (p : Path)
  | unlessClose
  | eachOpen (p : Path) (name : String)
  | eachClose
  | include (name : String) (args : List (String × Path))

inductive Node where
  | text (s : String)
  | var (p : Path) (m : Modifier)
  | unsecure (p : Path)
  | ifN (p : Path) (thenB : List Node) (elseB : Option (List Node))
  | unlessN (p : Path) (body : List Node)
  | eachN (p : Path) (name : String) (body : List Node)
  | includeN (name : String) (args : List (String × Path))
  deriving Repr

/-- §2.2 の予約語。 -/
def reserved : List String :=
  ["if", "unless", "else", "each", "as", "in", "of", "unsecure", "true", "false", "null", "include"]

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

def isAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

def isIdChar (c : Char) : Bool := isAlpha c || ('0' ≤ c && c ≤ '9') || c == '_'

/-- `WS?` -/
def wsOpt (cs : List Char) : List Char := cs.dropWhile isWs

/-- `WS+` -/
def wsPlus : List Char → Option (List Char)
  | c :: cs => if isWs c then some (wsOpt cs) else none
  | [] => none

/-- 識別子の字を最長に読む。キーワードの判定は呼び出し側が行う。 -/
def word (cs : List Char) : List Char × List Char := (cs.takeWhile isIdChar, cs.dropWhile isIdChar)

/-- `IDENT`：英字で始まり、予約語でない。 -/
def ident (w : List Char) : Option String :=
  match w with
  | c :: _ => if isAlpha c && !reserved.contains (String.ofList w) then some (String.ofList w) else none
  | [] => none

/-- `NAME_SEGMENT`：英字で始まる。`IDENT` と違い、予約語でもよい（`bnf.md` (7)）。 -/
def nameSeg (w : List Char) : Option String :=
  match w with
  | c :: _ => if isAlpha c then some (String.ofList w) else none
  | [] => none

/-- 文字 `c` で区切る。区切りが連続すれば空の区間ができ、区切りで始まる（終わる）なら、先頭（末尾）
に空の区間ができる。空の入力は、空の区間 1 つになる。 -/
def splitOnChar (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: xs =>
    if x == c then [] :: splitOnChar c xs
    else match splitOnChar c xs with
      | h :: t => (x :: h) :: t
      | [] => [[x]]

/-- `PATH`：`IDENT ("." IDENT)*`。 -/
def path (cs : List Char) : Option (Path × List Char) :=
  let run := cs.takeWhile (fun c => isIdChar c || c == '.')
  let rest := cs.dropWhile (fun c => isIdChar c || c == '.')
  if run.isEmpty then none else
  ((splitOnChar '.' run).mapM ident).map (fun p => (p, rest))

/-- `NAME`：`/` で始まり、`NAME_SEGMENT` を `/` でつないだもの。 -/
def includeName (cs : List Char) : Option (String × List Char) :=
  let run := cs.takeWhile (fun c => isIdChar c || c == '/')
  let rest := cs.dropWhile (fun c => isIdChar c || c == '/')
  match splitOnChar '/' run with
  | [] :: segs =>
    if segs.isEmpty || !segs.all (fun s => (nameSeg s).isSome) then none
    else some (String.ofList run, rest)
  | _ => none

/-- `INCLUDE_ARG ::= IDENT WS? "=" WS? PATH`。 -/
def includeArg (r : List Char) : Option ((String × Path) × List Char) := do
  let (k, r) := word r
  let key ← ident k
  match wsOpt r with
  | '=' :: r =>
    let (p, r) ← path (wsOpt r)
    some ((key, p), r)
  | _ => none

/-- `(WS+ INCLUDE_ARG)*` を、空白で区切って読めるだけ読む。末尾の空白は消費せずに残す。
各引数は 1 文字以上を読むので、燃料は残りの長さで足りる。 -/
def includeArgs : Nat → List Char → Option (List (String × Path) × List Char)
  | 0, r => some ([], r)
  | n + 1, r =>
    match r with
    | c :: _ =>
      if !isWs c then some ([], r) else
      let r' := wsOpt r
      if r'.isEmpty then some ([], r) else do
        let (kv, r) ← includeArg r'
        let (rest, r) ← includeArgs n r
        some (kv :: rest, r)
    | [] => some ([], [])

/-- `WS+ PATH WS?`（`if`、`unless`、`unsecure` の残り）。 -/
def spacedPath (r : List Char) : Option Path := do
  let r ← wsPlus r
  let (p, r) ← path r
  if (wsOpt r).isEmpty then some p else none

/-- `WS+ PATH WS+ "as" WS+ IDENT WS?`（`each` の残り）。 -/
def eachTail (r : List Char) : Option (Path × String) := do
  let r ← wsPlus r
  let (p, r) ← path r
  let r ← wsPlus r
  let (as_, r) := word r
  if as_ = "as".toList then do
    let r ← wsPlus r
    let (nm, r) := word r
    let name ← ident nm
    if (wsOpt r).isEmpty then some (p, name) else none
  else none

/-- `WS+ NAME INCLUDE_ARGS? WS?`（`include` の残り）。同じ引数名は二つ書けない。 -/
def includeTail (r : List Char) : Option Tag := do
  let r ← wsPlus r
  let (name, r) ← includeName r
  let (args, r) ← includeArgs (r.length + 1) r
  if !(wsOpt r).isEmpty then none else
  if !(args.map Prod.fst).Nodup then none else
  some (.include name args)

/-- `MODIFIER?`：先頭の `?` か `!` を修飾子として外す。 -/
def modSplit (r : List Char) : Modifier × List Char :=
  match r with
  | '?' :: t => (.nullable, t)
  | '!' :: t => (.required, t)
  | _ => (.none, r)

/-- `VAR ::= WS? PATH MODIFIER? WS?` -/
def varTag (inner : List Char) : Option Tag := do
  let (p, r) ← path (wsOpt inner)
  let (m, r) := modSplit r
  if (wsOpt r).isEmpty then some (.var p m) else none

def parseTag (inner : List Char) : Option Tag :=
  match inner with
  | '#' :: r =>
    let (w, r) := word (wsOpt r)
    if w = "if".toList then (spacedPath r).map .ifOpen
    else if w = "unless".toList then (spacedPath r).map .unlessOpen
    else if w = "else".toList then (if (wsOpt r).isEmpty then some .elseTag else none)
    else if w = "each".toList then (eachTail r).map fun (p, name) => .eachOpen p name
    else none
  | '/' :: r =>
    let (w, r) := word (wsOpt r)
    if !(wsOpt r).isEmpty then none
    else if w = "if".toList then some .ifClose
    else if w = "unless".toList then some .unlessClose
    else if w = "each".toList then some .eachClose
    else none
  | '!' :: r =>
    let (w, r) := word r
    if w = "unsecure".toList then (spacedPath r).map .unsecure
    else if w = "include".toList then includeTail r
    else none
  | _ => varTag inner

/-! ### ブロックの対応 -/

inductive FKind where
  | ifK (p : Path)
  | unlessK (p : Path)
  | eachK (p : Path) (name : String)

structure Frame where
  kind : FKind
  /-- いま集めている節。新しいものが先頭。 -/
  cur : List Node := []
  /-- `else` を見たとき、then 節。 -/
  thenPart : Option (List Node) := none

structure PState where
  top : List Node := []
  stack : List Frame := []

def PState.add (st : PState) (n : Node) : PState :=
  match st.stack with
  | [] => { st with top := n :: st.top }
  | f :: fs => { st with stack := { f with cur := n :: f.cur } :: fs }

def Frame.close (f : Frame) : Option Node :=
  match f.kind, f.thenPart with
  | .ifK p, none => some (.ifN p f.cur.reverse none)
  | .ifK p, some t => some (.ifN p t (some f.cur.reverse))
  | _, _ => none

def PState.step (st : PState) : Item → Option PState
  | .text s => some (st.add (.text s))
  | .tag inner => do
    match ← parseTag inner with
    | .var p m => some (st.add (.var p m))
    | .unsecure p => some (st.add (.unsecure p))
    | .include name args => some (st.add (.includeN name args))
    | .ifOpen p => some { st with stack := { kind := .ifK p } :: st.stack }
    | .unlessOpen p => some { st with stack := { kind := .unlessK p } :: st.stack }
    | .eachOpen p name => some { st with stack := { kind := .eachK p name } :: st.stack }
    | .elseTag =>
      match st.stack with
      | { kind := .ifK p, cur, thenPart := none } :: fs =>
        some { st with stack := { kind := .ifK p, cur := [], thenPart := some cur.reverse } :: fs }
      | _ => none
    | .ifClose =>
      match st.stack with
      | f :: fs => match f.kind with
        | .ifK _ => do let n ← f.close; some (PState.add { st with stack := fs } n)
        | _ => none
      | [] => none
    | .unlessClose =>
      match st.stack with
      | { kind := .unlessK p, cur, .. } :: fs => some (PState.add { st with stack := fs } (.unlessN p cur.reverse))
      | _ => none
    | .eachClose =>
      match st.stack with
      | { kind := .eachK p name, cur, .. } :: fs => some (PState.add { st with stack := fs } (.eachN p name cur.reverse))
      | _ => none

def parse (items : List Item) : Option (List Node) := do
  let st ← items.foldlM PState.step {}
  if st.stack.isEmpty then some st.top.reverse else none

end Natsuzora
