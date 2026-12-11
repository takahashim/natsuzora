import Natsuzora.Contract.Ast
import Natsuzora.Contract.Lex

/-! Natsuzora Contract のパース（差分マーカーつき、`spec/contract-bnf.md`、`spec/contract.md`）。

型定義とブロックの中の差分マーカーは、世代ごとの 2 つの射影 `(現行, 次期)` に畳み込む。`+` のフィールドは次期だけ、
`-` のフィールドは現行だけ、`*` のフィールドは、左の型が現行、右の型が次期に入る。
`fuel` は、トークンの数の 4 倍より多ければ足りる（呼び出しの深さは、消費したトークンの数の定数倍で抑えられる）。 -/

namespace Natsuzora.Contract

/-- パースの状態：残りのトークンと、直前に消費したトークンの種類（改行か、`{` か）。 -/
structure PS where
  prevNl : Bool
  prevLb : Bool
  rest : List Tok

abbrev PM := StateT PS Option

def fail : PM α := fun _ => none

def peek : PM (Option Tok) := do return (← get).rest.head?

def adv : PM Unit :=
  modify fun s => match s.rest with
    | [] => s
    | t :: r => ⟨t == .newline, t == .lbrace, r⟩

/-- 改行とコメントを読み飛ばす。 -/
def skipGo : Bool → Bool → List Tok → PS
  | pn, pl, [] => ⟨pn, pl, []⟩
  | pn, pl, t :: r =>
    if t == .newline then skipGo true false r
    else if t == .comment then skipGo false false r
    else ⟨pn, pl, t :: r⟩

def skipSeps : PM Unit := modify fun s => skipGo s.prevNl s.prevLb s.rest

/-- フィールド（と型定義）は、新しい行で始まる（`spec/contract.md`、「フィールド区切り」）。 -/
def checkLineStart : PM Unit := do
  if (← get).prevNl then pure () else fail

/-- ブロックを閉じる `}` は、行の先頭にあるか、空のブロックの `{` の直後にある。 -/
def checkBlockEnd : PM Unit := do
  let s ← get
  if s.prevNl || s.prevLb then pure () else fail

def expectTok (t : Tok) : PM Unit := do
  if (← peek) == some t then adv else fail

def expectIdent : PM String := do
  match ← peek with
  | some (.ident s) => adv; return s
  | _ => fail

def expectTypeName : PM String := do
  match ← peek with
  | some (.typeName s) => adv; return s
  | _ => fail

def tryMarker : PM (Option Marker) := do
  match ← peek with
  | some .plus => adv; return some .added
  | some .minus => adv; return some .removed
  | some .star => adv; return some .changed
  | _ => return none

/-- `type` に型名が続く。 -/
def isTypeDef : PM Bool := do
  match (← get).rest with
  | .ident "type" :: .typeName _ :: _ => return true
  | _ => return false

def parseModifier : PM Modifier := do
  match ← peek with
  | some .question => adv; return .nullable
  | some .excl => adv; return .required
  | _ => return .none

def parseScalar : PM Ty := do
  let name ← expectIdent
  let s ← match name with
    | "string" => pure Scalar.string
    | "integer" => pure Scalar.integer
    | "bool" => pure Scalar.bool
    | "scalar" => pure Scalar.scalar
    | _ => fail
  return .scalar s (← parseModifier)

mutual
  /-- 型：`(現行, 次期)`。 -/
  def typePair : Nat → PM (Ty × Ty)
    | 0 => fail
    | n + 1 => do
      match ← peek with
      | some .lbracket =>
        adv
        expectTok .rbracket
        match ← peek with
        | some .lbrace =>
          let (c, x) ← bracedBody n
          return (.arr (.obj c), .arr (.obj x))
        | some (.typeName s) => adv; return (.arr (.ref s), .arr (.ref s))
        | _ => let t ← parseScalar; return (.arr t, .arr t)
      | some (.typeName s) => adv; return (.ref s, .ref s)
      | _ => let t ← parseScalar; return (t, t)

  /-- フィールドの型（`:` か `{` から後ろ）：`(現行, 次期)`。 -/
  def fieldTypes : Nat → Option Marker → PM (Ty × Ty)
    | 0, _ => fail
    | n + 1, marker => do
      match ← peek with
      | some .colon =>
        adv
        let (c, x) ← typePair n
        if (← peek) == some .arrow then
          if marker != some .changed then fail
          adv
          let (_, x') ← typePair n
          return (c, x')
        else
          if marker == some .changed then fail
          return (c, x)
      | some .lbrace =>
        if marker == some .changed then fail
        let (c, x) ← bracedBody n
        return (.obj c, .obj x)
      | _ => fail

  /-- `{` から `}` まで。 -/
  def bracedBody : Nat → PM (Props × Props)
    | 0 => fail
    | n + 1 => do
      adv
      let r ← bodyLoop n .nil .nil
      expectTok .rbrace
      return r

  /-- フィールドの並び。`cur`、`nxt` は、ここまでの現行、次期の射影。 -/
  def bodyLoop : Nat → Props → Props → PM (Props × Props)
    | 0, _, _ => fail
    | n + 1, cur, nxt => do
      skipSeps
      match ← peek with
      | none => return (cur, nxt)
      | some .rbrace => checkBlockEnd; return (cur, nxt)
      | _ =>
        checkLineStart
        let marker ← tryMarker
        let name ← expectIdent
        if cur.has name || nxt.has name then fail
        let (c, x) ← fieldTypes n marker
        let cur' := if marker == some .added then cur else cur.snoc name c
        let nxt' := if marker == some .removed then nxt else nxt.snoc name x
        bodyLoop n cur' nxt'
end

/-- 型定義（`type` から `}` まで）。名前と、型定義の本体と、世代ごとの本体。 -/
def typeDef (n : Nat) (marker : Option Marker) : PM (String × TypeDoc) := do
  if marker == some .changed then fail
  adv
  let name ← expectTypeName
  if (← peek) != some .lbrace then fail
  let (c, x) ← bracedBody n
  let td : TypeDoc := match marker with
    | some .added => ⟨marker, x, none⟩
    | none => ⟨marker, c, if x == c then none else some x⟩
    | _ => ⟨marker, c, none⟩
  return (name, td)

/-- ファイル全体：型定義とルートのフィールド。`seen` は、フィールドが 1 つ以上ある。 -/
def fileLoop : Nat → Bool → List (String × TypeDoc) → List (String × FieldDoc) →
    PM (List (String × TypeDoc) × List (String × FieldDoc))
  | 0, _, _, _ => fail
  | n + 1, seen, types, fields => do
    skipSeps
    match ← peek with
    | none => return (types, fields)
    | _ =>
      checkLineStart
      let marker ← tryMarker
      if (← isTypeDef) then
        let (name, td) ← typeDef n marker
        if seen || types.any (·.1 == name) then fail
        fileLoop n seen (types ++ [(name, td)]) fields
      else match ← peek with
        | some (.ident name) =>
          adv
          let (c, x) ← fieldTypes n marker
          if fields.any (·.1 == name) then fail
          let fd : FieldDoc := match marker with
            | some .added => ⟨marker, x, none⟩
            | some .removed => ⟨marker, c, none⟩
            | some .changed => ⟨marker, c, some x⟩
            | none => ⟨marker, c, if x == c then none else some x⟩
          fileLoop n true types (fields ++ [(name, fd)])
        | _ => fail

-- 型参照が、すべて定義済みの型を指す（`spec/contract.md`、「型の解決」）。
mutual
  def Ty.refsDefined (defs : List String) : Ty → Bool
    | .ref n => defs.contains n
    | .arr t => t.refsDefined defs
    | .obj ps => ps.refsDefined defs
    | .scalar _ _ => true

  def Props.refsDefined (defs : List String) : Props → Bool
    | .nil => true
    | .cons _ t r => t.refsDefined defs && r.refsDefined defs
end

def Doc.refsDefined (d : Doc) : Bool :=
  let defs := d.types.map (·.1)
  d.types.all (fun (_, t) => t.body.refsDefined defs && (t.nxt.all (·.refsDefined defs))) &&
    d.fields.all fun (_, f) => f.cur.refsDefined defs && (f.nxt.all (·.refsDefined defs))

/-- 字句列のパース。 -/
def parseTokens (ts : List Tok) : Option Doc := do
  let ((types, fields), _) ← (fileLoop (4 * ts.length + 4) false [] []).run ⟨true, false, ts⟩
  let d : Doc := ⟨types, fields⟩
  if d.refsDefined then some d else none

end Natsuzora.Contract
