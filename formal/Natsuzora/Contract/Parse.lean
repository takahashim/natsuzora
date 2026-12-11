import Natsuzora.Contract.Ast
import Natsuzora.Contract.Lex
import Natsuzora.Spec.ContractParse

/-! Natsuzora Contract のパース（差分マーカーつき、`spec/contract-bnf.md`、`spec/contract.md`）。仕様は
`Spec/ContractParse.lean`。

関数は、トークンの列の先頭から読めるだけ読み、残りを返す。仕様の文法と同じ形に、行（`line_end`）を単位にして書く。
型定義とブロックの中の差分マーカーは、先に項目（`Entry`）の列にして、あとで世代ごとの 2 つの射影に畳み込む（`foldEntries`）。
`fuel` は、トークンの数の 3 倍より多ければ足りる。 -/

namespace Natsuzora.Contract

/-- `line_end ::= comment? newline` を読む。 -/
def lineEnd : List Tok → Option (List Tok)
  | .newline :: r => some r
  | .comment :: .newline :: r => some r
  | _ => none

def parseModifier : List Tok → Modifier × List Tok
  | .question :: r => (.nullable, r)
  | .excl :: r => (.required, r)
  | r => (.none, r)

def builtinOf : String → Option Scalar
  | "string" => some .string
  | "integer" => some .integer
  | "bool" => some .bool
  | "scalar" => some .scalar
  | _ => none

def parseScalar : List Tok → Option (Ty × List Tok)
  | .ident n :: r =>
    match builtinOf n with
    | some s => some (.scalar s (parseModifier r).1, (parseModifier r).2)
    | none => none
  | _ => none

/-- マーカー（あれば）を読む。 -/
def markerOf : List Tok → Option Marker × List Tok
  | .plus :: r => (some .added, r)
  | .minus :: r => (some .removed, r)
  | .star :: r => (some .changed, r)
  | r => (none, r)

/-- 項目の列を、世代ごとの 2 つの射影に畳み込む。名前が重複すれば `none`。 -/
def foldEntries : List Entry → Option (Props × Props)
  | [] => some (.nil, .nil)
  | (m, n, a, b) :: es =>
    if es.any (·.2.1 == n) then none
    else match foldEntries es with
      | none => none
      | some (c, x) =>
        some (if m == some .added then c else .cons n a c, if m == some .removed then x else .cons n b x)

mutual
  /-- 矢印のない型：`(現行, 次期)`。 -/
  def typePair : Nat → List Tok → Option ((Ty × Ty) × List Tok)
    | 0, _ => none
    | n + 1, ts =>
      match ts with
      | .lbracket :: ts1 =>
        match ts1 with
        | .rbracket :: ts2 =>
          match ts2 with
          | .lbrace :: _ =>
            match bracedBody n ts2 with
            | some ((c, x), r) => some ((.arr (.obj c), .arr (.obj x)), r)
            | none => none
          | .typeName s :: r => some ((.arr (.ref s), .arr (.ref s)), r)
          | _ =>
            match parseScalar ts2 with
            | some (t, r) => some ((.arr t, .arr t), r)
            | none => none
        | _ => none
      | .typeName s :: r => some ((.ref s, .ref s), r)
      | _ =>
        match parseScalar ts with
        | some (t, r) => some ((t, t), r)
        | none => none

  /-- フィールドの型（`:` か `{` から後ろ）：`(現行, 次期)`。 -/
  def fieldTypes : Nat → Option Marker → List Tok → Option ((Ty × Ty) × List Tok)
    | 0, _, _ => none
    | n + 1, m, ts =>
      match ts with
      | .colon :: ts1 =>
        match typePair n ts1 with
        | none => none
        | some ((c, x), r) =>
          match r with
          | .arrow :: r1 =>
            if m == some .changed then
              match typePair n r1 with
              | some ((_, x'), r2) => some ((c, x'), r2)
              | none => none
            else none
          | _ => if m == some .changed then none else some ((c, x), r)
      | .lbrace :: _ =>
        if m == some .changed then none
        else
          match bracedBody n ts with
          | some ((c, x), r) => some ((.obj c, .obj x), r)
          | none => none
      | _ => none

  /-- ブロック：`{` から `}` まで。 -/
  def bracedBody : Nat → List Tok → Option ((Props × Props) × List Tok)
    | 0, _ => none
    | n + 1, ts =>
      match ts with
      | .lbrace :: ts1 =>
        match ts1 with
        | .rbrace :: r => some ((.nil, .nil), r)
        | _ =>
          match lineEnd ts1 with
          | none => none
          | some ts2 =>
            match lines n ts2 with
            | some (es, .rbrace :: r) =>
              match foldEntries es with
              | some cx => some (cx, r)
              | none => none
            | _ => none
      | _ => none

  /-- フィールド：マーカー、名前、型。 -/
  def field : Nat → List Tok → Option (Entry × List Tok)
    | 0, _ => none
    | n + 1, ts =>
      match (markerOf ts).2 with
      | .ident nm :: ts2 =>
        match fieldTypes n (markerOf ts).1 ts2 with
        | some ((c, x), r) => some (((markerOf ts).1, nm, c, x), r)
        | none => none
      | _ => none

  /-- `(field? line_end)*`。フィールドでも行末でもないトークンか、行末のないフィールドの手前で止まる。 -/
  def lines : Nat → List Tok → Option (List Entry × List Tok)
    | 0, _ => none
    | n + 1, ts =>
      match lineEnd ts with
      | some r => lines n r
      | none =>
        match ts with
        | .plus :: _ | .minus :: _ | .star :: _ | .ident _ :: _ =>
          match field n ts with
          | none => none
          | some (e, r) =>
            match lineEnd r with
            | some r' =>
              match lines n r' with
              | some (es, r'') => some (e :: es, r'')
              | none => none
            | none => some ([], ts)
        | _ => some ([], ts)
end

/-- 型定義の始まり：マーカー（あれば）、`type`、型名。 -/
def typeDefStart (ts : List Tok) : Bool :=
  match (markerOf ts).2 with
  | .ident "type" :: .typeName _ :: _ => true
  | _ => false

/-- 型定義：`add_remove_marker? "type" type_name block`。 -/
def typeDef (n : Nat) (ts : List Tok) : Option ((String × TypeDoc) × List Tok) :=
  match (markerOf ts).2 with
  | .ident "type" :: .typeName name :: ts2 =>
    if (markerOf ts).1 == some .changed then none
    else
      match ts2 with
      | .lbrace :: _ =>
        match bracedBody n ts2 with
        | some ((c, x), r) =>
          some ((name, ⟨(markerOf ts).1, if (markerOf ts).1 == some .added then x else c,
            if (markerOf ts).1 == none && x != c then some x else none⟩), r)
        | none => none
      | _ => none
  | _ => none

/-- 型定義の節：`(type_def? line_end)*`。最後の型定義は、改行なしでもよい。 -/
def typesLoop : Nat → List Tok → Option (List (String × TypeDoc) × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match lineEnd ts with
    | some r => typesLoop n r
    | none =>
      if typeDefStart ts then
        match typeDef n ts with
        | none => none
        | some (t, r) =>
          match lineEnd r with
          | some r' =>
            match typesLoop n r' with
            | some (ts', r'') => some (t :: ts', r'')
            | none => none
          | none => some ([], ts)
      else some ([], ts)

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

/-- 名前が重複しない。 -/
def nodupNames : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupNames xs

/-- ルートの節：`(field? line_end)* (field? comment?)`。 -/
def rootLines (n : Nat) (ts : List Tok) : Option (List Entry) :=
  match lines n ts with
  | none => none
  | some (es, rest) =>
    if rest == [] || rest == [.comment] then some es
    else
      match field n rest with
      | some (e, r) => if r == [] || r == [.comment] then some (es ++ [e]) else none
      | none => none

/-- 文書：型定義の節とルートの節。ファイルの最後が、改行のない型定義でもよい。 -/
def parseTokens (ts : List Tok) : Option Doc :=
  let n := 3 * ts.length + 8
  match typesLoop n ts with
  | none => none
  | some (types, rest) =>
    let fin (types : List (String × TypeDoc)) (es : List Entry) : Option Doc :=
      if nodupNames (types.map (·.1)) && nodupNames (es.map (·.2.1)) then
        let d : Doc := ⟨types, es.map Entry.toField⟩
        if d.refsDefined then some d else none
      else none
    if typeDefStart rest then
      match typeDef n rest with
      | some (t, r) => if r == [] || r == [.comment] then fin (types ++ [t]) [] else none
      | none => none
    else
      match rootLines n rest with
      | some es => fin types es
      | none => none

end Natsuzora.Contract
