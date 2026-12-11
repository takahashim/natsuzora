import Natsuzora.Contract.Parse
import Natsuzora.Spec.ContractValidate
import Natsuzora.Value

/-! Natsuzora Contract の検証（`spec/contract.md`、「検証」、「型の解決」、「2世代記法」）。 -/

namespace Natsuzora.Contract

/-- 検証の結果：成功、または、データの位置（`$`、`.キー`、`[添字]` の連なり）つきの誤り。 -/
inductive VResult where
  | ok
  | error (path : String)

-- 型に現れる型参照の名前。
mutual
  def Ty.refs : Ty → List String
    | .ref k => [k]
    | .arr t => t.refs
    | .obj ps => ps.refs
    | .scalar _ _ => []

  def Props.refs : Props → List String
    | .nil => []
    | .cons _ t r => t.refs ++ r.refs
end

/-- 型の到達性の確認の結果。 -/
inductive RRes where
  | ok (seen : List String)
  | bad
  | fuel

/-- 型の到達性：作業リスト `todo` の名前から辿れる型参照が、すべて、使える型を指す。`seen` は、展開した名前。
`fuel` は、`refsFuel` より大きければ足りる。 -/
def refsGo (defs : List (String × Props)) : Nat → List String → List String → RRes
  | 0, _, _ => .fuel
  | _ + 1, seen, [] => .ok seen
  | f + 1, seen, k :: rest =>
    if seen.contains k then refsGo defs f seen rest
    else match lookupType k defs with
      | none => .bad
      | some ps => refsGo defs f (k :: seen) (ps.refs ++ rest)

/-- 展開していない型定義の、参照の数と 1 の合計。 -/
def pending : List (String × Props) → List String → Nat
  | [], _ => 0
  | (k, ps) :: r, seen => (if seen.contains k then 0 else ps.refs.length + 1) + pending r seen

def refsFuel (defs : List (String × Props)) (root : Props) : Nat := root.refs.length + pending defs [] + 1

-- 値の大きさ（検証の `fuel` を決める）。
mutual
  def vsize : Value → Nat
    | .arr xs => vsizeList xs + 1
    | .obj kvs => vsizePairs kvs + 1
    | _ => 1

  def vsizeList : List Value → Nat
    | [] => 0
    | x :: xs => vsize x + vsizeList xs

  def vsizePairs : List (String × Value) → Nat
    | [] => 0
    | (_, v) :: rest => vsize v + vsizePairs rest
end

/-- 必須のキーのうち、データにない最初のもの。 -/
def missing : List String → List (String × Value) → Option String
  | [], _ => none
  | k :: r, kvs => if (assoc k kvs).isSome then missing r kvs else some k

def renderIdx (i : Nat) : String := "[" ++ toString i ++ "]"

/-- スカラー型が、値を受け入れる（null を除く）。 -/
def Scalar.accepts (s : Scalar) (m : Modifier) : Value → Bool
  | .str v => (s == .string || s == .scalar) && !(m == .required && v == "")
  | .int i => (s == .integer || s == .scalar) && -intMax ≤ i && i ≤ intMax
  | .bool _ => s == .bool
  | _ => false

/-- オブジェクトのフィールドを、1 つずつ検証する（`rec` は、1 段下の値の検証）。 -/
def validateProps (rec : Ty → Value → String → VResult) (kvs : List (String × Value)) (p : String) :
    Props → VResult
  | .nil => .ok
  | .cons k t r =>
    match assoc k kvs with
    | none => validateProps rec kvs p r
    | some v =>
      match rec t v (p ++ "." ++ k) with
      | .ok => validateProps rec kvs p r
      | e => e

/-- 配列の要素を、1 つずつ検証する。 -/
def validateItems (rec : Ty → Value → String → VResult) (t : Ty) (p : String) : List Value → Nat → VResult
  | [], _ => .ok
  | x :: xs, i =>
    match rec t x (p ++ renderIdx i) with
    | .ok => validateItems rec t p xs (i + 1)
    | e => e

/-- オブジェクトの型で、値を検証する。必須のキーがない誤りが、先。 -/
def validateObj (rec : Ty → Value → String → VResult) (ps : Props) (v : Value) (p : String) : VResult :=
  match v with
  | .obj kvs =>
    match missing ps.names kvs with
    | some k => .error (p ++ "." ++ k)
    | none => validateProps rec kvs p ps
  | _ => .error p

/-- 型で値を検証する 1 段。`rec` は、1 段下（子の値）の検証。 -/
def validateStep (defs : List (String × Props)) (rec : Ty → Value → String → VResult) :
    Ty → Value → String → VResult
  | .scalar s m, v, p =>
    match v with
    | .null => if m == .nullable then .ok else .error p
    | _ => if s.accepts m v then .ok else .error p
  | .obj ps, v, p => validateObj rec ps v p
  | .arr t, v, p =>
    match v with
    | .arr xs => validateItems rec t p xs 0
    | _ => .error p
  | .ref k, v, p =>
    match lookupType k defs with
    | some ps => validateObj rec ps v p
    | none => .error p

/-- 型で値を検証する。`fuel` は、値の深さより大きければ足りる。 -/
def validate (defs : List (String × Props)) : Nat → Ty → Value → String → VResult
  | 0 => fun _ _ p => .error p
  | n + 1 => validateStep defs (validate defs n)

/-- 型の確認：ルートから辿れる型参照が、すべて、世代で使える型を指す。 -/
def refsCheck (d : Doc) (g : Target) : Option (List String) :=
  let defs := availableTypes d g
  let root := propsOfFields g d.fields
  match refsGo defs (refsFuel defs root) [] root.refs with
  | .ok s => some s
  | _ => none

/-- 検証：世代の契約で、データ（ルートはオブジェクト）を検証する。 -/
def validateDoc (d : Doc) (g : Target) (data : Value) : VResult :=
  match refsCheck d g with
  | none => .error "$"
  | some _ => validate (availableTypes d g) (vsize data + 2) (.obj (propsOfFields g d.fields)) data "$"

end Natsuzora.Contract
