/-! Natsuzora Contract の構文木（`spec/contract.md`）。

契約の型（`Ty`）と、パースした文書（`Doc`）。型定義とブロックの中の差分マーカーは、パースのときに、現行世代と
次期世代の 2 つの射影に畳み込む（`spec/contract.md`、「差分マーカー」）ので、`Ty` にマーカーは残らない。 -/

namespace Natsuzora.Contract

inductive Scalar where
  | string | integer | bool | scalar
  deriving DecidableEq

inductive Modifier where
  | none | nullable | required
  deriving DecidableEq

inductive Marker where
  | added | removed | changed
  deriving DecidableEq

mutual
  /-- 契約の型。オブジェクトのフィールドは、すべて必須である（`spec/contract.md`、「検証」）。 -/
  inductive Ty where
    | scalar (s : Scalar) (m : Modifier)
    | obj (ps : Props)
    | arr (t : Ty)
    | ref (name : String)
    deriving DecidableEq

  /-- オブジェクトのフィールドの並び（書いた順）。 -/
  inductive Props where
    | nil
    | cons (name : String) (t : Ty) (rest : Props)
    deriving DecidableEq
end

namespace Props

def has (n : String) : Props → Bool
  | .nil => false
  | .cons k _ r => k == n || has n r

def snoc (ps : Props) (n : String) (t : Ty) : Props :=
  match ps with
  | .nil => .cons n t .nil
  | .cons k u r => .cons k u (snoc r n t)

def names : Props → List String
  | .nil => []
  | .cons k _ r => k :: names r

end Props

/-- フィールド：`cur` は現行世代の型（`+` のフィールドは、次期世代の型）。`nxt` は、次期世代で型が違うときの型。 -/
structure FieldDoc where
  marker : Option Marker
  cur : Ty
  nxt : Option Ty

/-- 型定義：`body` は現行世代の本体（`+` の型は、次期世代の本体）。`nxt` は、マーカーのない型の、次期世代の本体。 -/
structure TypeDoc where
  marker : Option Marker
  body : Props
  nxt : Option Props

structure Doc where
  types : List (String × TypeDoc)
  fields : List (String × FieldDoc)

/-- 検証する世代。 -/
inductive Target where
  | current | next
  deriving DecidableEq

end Natsuzora.Contract
