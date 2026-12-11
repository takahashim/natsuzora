import Natsuzora.Spec.ContractTypes
import Natsuzora.Spec.ContractParse

/-! Natsuzora Contract の検証（`spec/contract.md`、「検証」、「型の解決」、「2世代記法」）。

`Valid defs t v`：値 `v` は、型 `t` に合う（`defs` は、検証する世代で使える型定義）。
`Bad defs t v p q`：`v` を `t` で検証すると、位置 `q`（基準の位置 `p` の下）に誤りがある。
どの誤りを報告するかは、仕様に決めない（`spec/contract.md`、「検証」）。 -/

namespace Natsuzora.Contract

/-- 世代で使える型：マーカーなしはどちらでも、`+` は次期だけ、`-` は現行だけ。 -/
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

/-- ルートのフィールドの、世代でのオブジェクト。 -/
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

/-- 整数の範囲（`-(2^53-1)` から `2^53-1`）。 -/
def safeMax : Int := 9007199254740991

/-- データのオブジェクトの検索：最初に現れるキー。 -/
inductive Lookup : String → List (String × Value) → Value → Prop where
  | here (k : String) (v : Value) (r : List (String × Value)) : Lookup k ((k, v) :: r) v
  | there (k k' : String) (v w : Value) (r : List (String × Value)) :
      k ≠ k' → Lookup k r w → Lookup k ((k', v) :: r) w

mutual
  /-- 値は、型に合う。 -/
  inductive Valid (defs : List (String × Props)) : Ty → Value → Prop where
    | null (s : Scalar) : Valid defs (.scalar s .nullable) .null
    | str (s : Scalar) (m : Modifier) (v : String) :
        (s = .string ∨ s = .scalar) → (m = .required → v ≠ "") → Valid defs (.scalar s m) (.str v)
    | int (s : Scalar) (m : Modifier) (i : Int) :
        (s = .integer ∨ s = .scalar) → -safeMax ≤ i → i ≤ safeMax → Valid defs (.scalar s m) (.int i)
    | bool (m : Modifier) (b : Bool) : Valid defs (.scalar .bool m) (.bool b)
    | arr (t : Ty) (xs : List Value) : ValidItems defs t xs → Valid defs (.arr t) (.arr xs)
    | obj (ps : Props) (kvs : List (String × Value)) :
        ValidProps defs ps kvs → Valid defs (.obj ps) (.obj kvs)
    | ref (k : String) (ps : Props) (v : Value) :
        lookupType k defs = some ps → Valid defs (.obj ps) v → Valid defs (.ref k) v

  inductive ValidItems (defs : List (String × Props)) : Ty → List Value → Prop where
    | nil (t : Ty) : ValidItems defs t []
    | cons (t : Ty) (x : Value) (xs : List Value) :
        Valid defs t x → ValidItems defs t xs → ValidItems defs t (x :: xs)

  /-- すべてのフィールドは必須で、キーがあり、値が型に合う。 -/
  inductive ValidProps (defs : List (String × Props)) : Props → List (String × Value) → Prop where
    | nil (kvs : List (String × Value)) : ValidProps defs .nil kvs
    | cons (k : String) (t : Ty) (r : Props) (kvs : List (String × Value)) (v : Value) :
        Lookup k kvs v → Valid defs t v → ValidProps defs r kvs → ValidProps defs (.cons k t r) kvs
end

mutual
  /-- 値を型で検証すると、位置 `q` に誤りがある。`p` は、この値の位置。 -/
  inductive Bad (defs : List (String × Props)) : Ty → Value → String → String → Prop where
    | scalar (s : Scalar) (m : Modifier) (v : Value) (p : String) :
        ¬ Valid defs (.scalar s m) v → Bad defs (.scalar s m) v p p
    | objNot (ps : Props) (v : Value) (p : String) :
        (∀ kvs, v ≠ .obj kvs) → Bad defs (.obj ps) v p p
    | obj (ps : Props) (kvs : List (String × Value)) (p q : String) :
        BadProps defs ps kvs p q → Bad defs (.obj ps) (.obj kvs) p q
    | arrNot (t : Ty) (v : Value) (p : String) :
        (∀ xs, v ≠ .arr xs) → Bad defs (.arr t) v p p
    | arr (t : Ty) (xs : List Value) (p q : String) :
        BadItems defs t xs 0 p q → Bad defs (.arr t) (.arr xs) p q
    | ref (k : String) (ps : Props) (v : Value) (p q : String) :
        lookupType k defs = some ps → Bad defs (.obj ps) v p q → Bad defs (.ref k) v p q
    /-- 型定義が見つからない参照。型の確認（`RefsAvailable`）が先に誤りにするので、ここには来ない。 -/
    | refMissing (k : String) (v : Value) (p : String) :
        lookupType k defs = none → Bad defs (.ref k) v p p

  inductive BadItems (defs : List (String × Props)) : Ty → List Value → Nat → String → String → Prop where
    | head (t : Ty) (x : Value) (xs : List Value) (i : Nat) (p q : String) :
        Bad defs t x (p ++ "[" ++ toString i ++ "]") q → BadItems defs t (x :: xs) i p q
    | tail (t : Ty) (x : Value) (xs : List Value) (i : Nat) (p q : String) :
        BadItems defs t xs (i + 1) p q → BadItems defs t (x :: xs) i p q

  inductive BadProps (defs : List (String × Props)) : Props → List (String × Value) → String → String → Prop where
    | missing (k : String) (t : Ty) (r : Props) (kvs : List (String × Value)) (p : String) :
        (∀ v, ¬ Lookup k kvs v) → BadProps defs (.cons k t r) kvs p (p ++ "." ++ k)
    | child (k : String) (t : Ty) (r : Props) (kvs : List (String × Value)) (v : Value) (p q : String) :
        Lookup k kvs v → Bad defs t v (p ++ "." ++ k) q → BadProps defs (.cons k t r) kvs p q
    | rest (k : String) (t : Ty) (r : Props) (kvs : List (String × Value)) (p q : String) :
        BadProps defs r kvs p q → BadProps defs (.cons k t r) kvs p q
end

mutual
  /-- 型 `t` から、型名 `k` に辿り着く（型定義の中も辿る）。 -/
  inductive Reach (defs : List (String × Props)) : Ty → String → Prop where
    | ref (k : String) : Reach defs (.ref k) k
    | via (j : String) (ps : Props) (k : String) :
        lookupType j defs = some ps → ReachProps defs ps k → Reach defs (.ref j) k
    | arr (t : Ty) (k : String) : Reach defs t k → Reach defs (.arr t) k
    | obj (ps : Props) (k : String) : ReachProps defs ps k → Reach defs (.obj ps) k

  inductive ReachProps (defs : List (String × Props)) : Props → String → Prop where
    | head (n : String) (t : Ty) (r : Props) (k : String) : Reach defs t k → ReachProps defs (.cons n t r) k
    | tail (n : String) (t : Ty) (r : Props) (k : String) : ReachProps defs r k → ReachProps defs (.cons n t r) k
end

/-- ルートから辿れる型参照は、すべて、世代で使える型を指す。そうでなければ、データによらず誤り（位置は `$`）。 -/
def RefsAvailable (d : Doc) (g : Target) : Prop :=
  ∀ k, Reach (availableTypes d g) (.obj (propsOfFields g d.fields)) k →
    ∃ ps, lookupType k (availableTypes d g) = some ps

/-- 文書で、世代の契約に、データが合う。 -/
def ValidDoc (d : Doc) (g : Target) (v : Value) : Prop :=
  RefsAvailable d g ∧ Valid (availableTypes d g) (.obj (propsOfFields g d.fields)) v

end Natsuzora.Contract
