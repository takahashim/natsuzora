import Natsuzora.Contract.Parse
import Natsuzora.Value

/-! Natsuzora Contract の検証（`spec/contract.md`、「検証」、「型の解決」、「2世代記法」）。 -/

namespace Natsuzora.Contract

/-- 検証の結果：成功、または、データの位置（`$`、`.キー`、`[添字]` の連なり）つきの誤り。 -/
inductive VResult where
  | ok
  | error (path : String)

/-- マーカーのない型と、世代で使える型。 -/
def TypeDoc.available (t : TypeDoc) (g : Target) : Bool :=
  match t.marker, g with
  | none, _ => true
  | some .added, .current => false
  | some .added, .next => true
  | some .removed, .current => true
  | some .removed, .next => false
  | some .changed, _ => false

/-- 世代の型定義の本体。 -/
def TypeDoc.bodyFor (t : TypeDoc) (g : Target) : Props :=
  match t.marker, g, t.nxt with
  | none, .next, some x => x
  | _, _, _ => t.body

/-- 世代でのフィールドの型。そのフィールドがない世代では `none`。 -/
def FieldDoc.forTarget (f : FieldDoc) (g : Target) : Option Ty :=
  match f.marker, g with
  | none, .current => some f.cur
  | none, .next => some (f.nxt.getD f.cur)
  | some .added, .current => none
  | some .added, .next => some f.cur
  | some .removed, .current => some f.cur
  | some .removed, .next => none
  | some .changed, .current => some f.cur
  | some .changed, .next => f.nxt

def propsOfFields (g : Target) : List (String × FieldDoc) → Props
  | [] => .nil
  | (k, f) :: r =>
    match f.forTarget g with
    | some t => .cons k t (propsOfFields g r)
    | none => propsOfFields g r

/-- 世代で使える型定義：`(名前, 本体)`。 -/
def availableTypes (d : Doc) (g : Target) : List (String × Props) :=
  d.types.filterMap fun (k, t) => if t.available g then some (k, t.bodyFor g) else none

def lookupType (k : String) : List (String × Props) → Option Props
  | [] => none
  | (k', ps) :: r => if k == k' then some ps else lookupType k r

mutual
  def Ty.size : Ty → Nat
    | .arr t => t.size + 1
    | .obj ps => ps.size + 1
    | _ => 1

  def Props.size : Props → Nat
    | .nil => 0
    | .cons _ t r => t.size + r.size + 1
end

-- 型の到達性：ルートから辿れる型参照が、すべて、世代で使える型を指す。`fuel` は、型の節の総数より多ければ足りる。
-- `seen` は、辿った型。
mutual
  def Ty.refsAvailable (defs : List (String × Props)) : Nat → List String → Ty → Option (List String)
    | 0, _, _ => none
    | n + 1, seen, .ref k =>
      if seen.contains k then some seen
      else match lookupType k defs with
        | some ps => Props.refsAvailable defs n (k :: seen) ps
        | none => none
    | n + 1, seen, .arr t => Ty.refsAvailable defs n seen t
    | n + 1, seen, .obj ps => Props.refsAvailable defs n seen ps
    | _ + 1, seen, .scalar _ _ => some seen

  def Props.refsAvailable (defs : List (String × Props)) : Nat → List String → Props → Option (List String)
    | 0, _, _ => none
    | _ + 1, seen, .nil => some seen
    | n + 1, seen, .cons _ t r => do
      let seen' ← Ty.refsAvailable defs n seen t
      Props.refsAvailable defs n seen' r
end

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

-- 型で値を検証する。`fuel` は、値の大きさの 2 倍より多ければ足りる（型参照と、その中身で 2 歩）。
mutual
  def validate (defs : List (String × Props)) : Nat → Ty → Value → String → VResult
    | 0, _, _, p => .error p
    | _ + 1, .scalar s m, v, p =>
      match v with
      | .null => if m == .nullable then .ok else .error p
      | _ => if s.accepts m v then .ok else .error p
    | n + 1, .obj ps, .obj kvs, p =>
      match missing ps.names kvs with
      | some k => .error (p ++ "." ++ k)
      | none => validateProps defs n ps kvs p
    | _ + 1, .obj _, _, p => .error p
    | n + 1, .arr t, .arr xs, p => validateItems defs n t xs 0 p
    | _ + 1, .arr _, _, p => .error p
    | n + 1, .ref k, v, p =>
      match lookupType k defs with
      | some ps => validate defs n (.obj ps) v p
      | none => .error p

  def validateProps (defs : List (String × Props)) : Nat → Props → List (String × Value) → String → VResult
    | 0, _, _, p => .error p
    | _ + 1, .nil, _, _ => .ok
    | n + 1, .cons k t r, kvs, p =>
      match assoc k kvs with
      | none => validateProps defs n r kvs p
      | some v =>
        match validate defs n t v (p ++ "." ++ k) with
        | .ok => validateProps defs n r kvs p
        | e => e

  def validateItems (defs : List (String × Props)) : Nat → Ty → List Value → Nat → String → VResult
    | 0, _, _, _, p => .error p
    | _ + 1, _, [], _, _ => .ok
    | n + 1, t, x :: xs, i, p =>
      match validate defs n t x (p ++ renderIdx i) with
      | .ok => validateItems defs n t xs (i + 1) p
      | e => e
end

/-- 検証：世代の契約で、データ（ルートはオブジェクト）を検証する。 -/
def validateDoc (d : Doc) (g : Target) (data : Value) : VResult :=
  let defs := availableTypes d g
  let root := propsOfFields g d.fields
  match Props.refsAvailable defs (d.types.length * 8 + 8 + ((availableTypes d g).foldl (fun a (_, ps) => a + ps.size) 0 + root.size)) [] root with
  | none => .error "$"
  | some _ => validate defs (2 * vsize data + 4) (.obj root) data "$"

end Natsuzora.Contract
