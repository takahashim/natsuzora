import Natsuzora.Lexer

/-! 構文解析（`spec/bnf.md`、spec.md §4.2、§4.4〜§4.5、§2.2）。

タグの内側を bnf.md の規則に従って読み、ブロックの対応を取って木にする。
`include` は段階4で定義するまで、木を作らずに印だけ付ける。 -/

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
  | include

inductive Node where
  | text (s : String)
  | var (p : Path) (m : Modifier)
  | unsecure (p : Path)
  | ifN (p : Path) (thenB : List Node) (elseB : Option (List Node))
  | unlessN (p : Path) (body : List Node)
  | eachN (p : Path) (name : String) (body : List Node)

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
def word (cs : List Char) : List Char × List Char := cs.span isIdChar

/-- `IDENT`：英字で始まり、予約語でない。 -/
def ident (w : List Char) : Option String :=
  match w with
  | c :: _ => if isAlpha c && !reserved.contains (String.ofList w) then some (String.ofList w) else none
  | [] => none

/-- `PATH`：`IDENT ("." IDENT)*`。 -/
def path (cs : List Char) : Option (Path × List Char) :=
  let (run, rest) := cs.span (fun c => isIdChar c || c == '.')
  if run.isEmpty then none else
  ((String.ofList run).splitOn "." |>.mapM (fun s => ident s.toList)).map (fun p => (p, rest))

def parseTag (inner : List Char) : Option Tag :=
  match inner with
  | '#' :: r =>
    let (w, r) := word (wsOpt r)
    match String.ofList w with
    | "if" => do
      let r ← wsPlus r
      let (p, r) ← path r
      if (wsOpt r).isEmpty then some (.ifOpen p) else none
    | "unless" => do
      let r ← wsPlus r
      let (p, r) ← path r
      if (wsOpt r).isEmpty then some (.unlessOpen p) else none
    | "else" => if (wsOpt r).isEmpty then some .elseTag else none
    | "each" => do
      let r ← wsPlus r
      let (p, r) ← path r
      let r ← wsPlus r
      let (as_, r) := word r
      if String.ofList as_ != "as" then none else
      let r ← wsPlus r
      let (nm, r) := word r
      let name ← ident nm
      if (wsOpt r).isEmpty then some (.eachOpen p name) else none
    | _ => none
  | '/' :: r =>
    let (w, r) := word (wsOpt r)
    if !(wsOpt r).isEmpty then none else
    match String.ofList w with
    | "if" => some .ifClose
    | "unless" => some .unlessClose
    | "each" => some .eachClose
    | _ => none
  | '!' :: r =>
    let (w, r) := word r
    match String.ofList w with
    | "unsecure" => do
      let r ← wsPlus r
      let (p, r) ← path r
      if (wsOpt r).isEmpty then some (.unsecure p) else none
    | "include" => some .include
    | _ => none
  | _ => do
    let (p, r) ← path (wsOpt inner)
    let (m, r) := match r with
      | '?' :: t => (Modifier.nullable, t)
      | '!' :: t => (Modifier.required, t)
      | _ => (Modifier.none, r)
    if (wsOpt r).isEmpty then some (.var p m) else none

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
  sawInclude : Bool := false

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
    | .include => some { st with sawInclude := true }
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

/-- 木と、`include` を含んでいたか。 -/
def parse (items : List Item) : Option (List Node × Bool) := do
  let st ← items.foldlM PState.step {}
  if st.stack.isEmpty then some (st.top.reverse, st.sawInclude) else none

end Natsuzora
