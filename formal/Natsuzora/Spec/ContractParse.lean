import Natsuzora.Spec.ContractTypes

/-! Natsuzora Contract の構文（`spec/contract-bnf.md`、`spec/contract.md`、「差分マーカー」、「フィールド区切り」）。

`DocP ts d`：トークンの列 `ts` が、文書 `d` になる。文法の規則は `spec/contract-bnf.md` の文法と同じ形で、
行の規則（フィールドは行の先頭から始まり、`}` も行の先頭にある）は、`line_end` で表す。
型定義とブロックの中の差分マーカーは、世代ごとの 2 つの射影（現行、次期）に畳み込む（`Fold`）。 -/

namespace Natsuzora.Contract

/-- マーカーのトークン（なければ空）。 -/
def markToks : Option Marker → List Tok
  | none => []
  | some .added => [.plus]
  | some .removed => [.minus]
  | some .changed => [.star]

/-- フィールドの 1 項目：マーカー、名前、現行世代の型、次期世代の型。 -/
abbrev Entry := Option Marker × String × Ty × Ty

/-- `line_end ::= comment? newline` -/
inductive LineEnd : List Tok → Prop where
  | nl : LineEnd [.newline]
  | cm : LineEnd [.comment, .newline]

/-- 組み込み型の名前。 -/
inductive Builtin : String → Scalar → Prop where
  | string : Builtin "string" .string
  | integer : Builtin "integer" .integer
  | bool : Builtin "bool" .bool
  | scalar : Builtin "scalar" .scalar

/-- `modifier?` -/
inductive ModToks : List Tok → Modifier → Prop where
  | none : ModToks [] .none
  | nullable : ModToks [.question] .nullable
  | required : ModToks [.excl] .required

/-- `scalar_type ::= builtin_type modifier?` -/
inductive ScalarP : List Tok → Ty → Prop where
  | mk (n : String) (s : Scalar) (mt : List Tok) (m : Modifier) :
      Builtin n s → ModToks mt m → ScalarP (.ident n :: mt) (.scalar s m)

/-- 差分マーカーを畳み込む。名前は重複せず、`+` は次期だけ、`-` は現行だけに入る。 -/
inductive Fold : List Entry → Props → Props → Prop where
  | nil : Fold [] .nil .nil
  | cons (m : Option Marker) (n : String) (a b : Ty) (es : List Entry) (c x : Props) :
      Fold es c x → n ∉ es.map (·.2.1) →
      Fold ((m, n, a, b) :: es)
        (if m = some .added then c else .cons n a c)
        (if m = some .removed then x else .cons n b x)

mutual
  /-- 矢印のない型 `type`：現行世代の型と次期世代の型。ブロックの中のマーカーで、2 つは違うことがある。 -/
  inductive TypeP : List Tok → Ty → Ty → Prop where
    | scalar (ts : List Tok) (t : Ty) : ScalarP ts t → TypeP ts t t
    | ref (n : String) : TypeP [.typeName n] (.ref n) (.ref n)
    | arrScalar (ts : List Tok) (t : Ty) :
        ScalarP ts t → TypeP (.lbracket :: .rbracket :: ts) (.arr t) (.arr t)
    | arrRef (n : String) : TypeP [.lbracket, .rbracket, .typeName n] (.arr (.ref n)) (.arr (.ref n))
    | arrBlock (ts : List Tok) (es : List Entry) (c x : Props) :
        BlockP ts es → Fold es c x →
        TypeP (.lbracket :: .rbracket :: ts) (.arr (.obj c)) (.arr (.obj x))

  /-- `field`：マーカーを含む。`*` は、`:` のあとに `左の型 -> 右の型` を書く。 -/
  inductive FieldP : List Tok → Entry → Prop where
    | typ (m : Option Marker) (n : String) (ts : List Tok) (c x : Ty) :
        m ≠ some .changed → TypeP ts c x →
        FieldP (markToks m ++ .ident n :: .colon :: ts) (m, n, c, x)
    | change (n : String) (t1 t2 : List Tok) (c c' x x' : Ty) :
        TypeP t1 c c' → TypeP t2 x' x →
        FieldP (.star :: .ident n :: .colon :: t1 ++ .arrow :: t2) (some .changed, n, c, x)
    | block (m : Option Marker) (n : String) (ts : List Tok) (es : List Entry) (c x : Props) :
        m ≠ some .changed → BlockP ts es → Fold es c x →
        FieldP (markToks m ++ .ident n :: ts) (m, n, .obj c, .obj x)

  /-- `block ::= "{" (line_end field_list)? "}"` -/
  inductive BlockP : List Tok → List Entry → Prop where
    | empty : BlockP [.lbrace, .rbrace] []
    | body (le ts : List Tok) (es : List Entry) :
        LineEnd le → LinesP ts es → BlockP (.lbrace :: le ++ ts ++ [.rbrace]) es

  /-- `field_list ::= (field? line_end)*` -/
  inductive LinesP : List Tok → List Entry → Prop where
    | nil : LinesP [] []
    | blank (le rest : List Tok) (es : List Entry) :
        LineEnd le → LinesP rest es → LinesP (le ++ rest) es
    | field (f le rest : List Tok) (e : Entry) (es : List Entry) :
        FieldP f e → LineEnd le → LinesP rest es → LinesP (f ++ le ++ rest) (e :: es)
end

/-- 型定義：`add_remove_marker? "type" type_name block`。名前と、世代ごとの本体。 -/
inductive TypeDefP : List Tok → String × TypeDoc → Prop where
  | mk (m : Option Marker) (n : String) (bs : List Tok) (es : List Entry) (c x : Props) :
      m ≠ some .changed → BlockP bs es → Fold es c x →
      TypeDefP (markToks m ++ .ident "type" :: .typeName n :: bs)
        (n, ⟨m, if m = some .added then x else c, if m = none ∧ x ≠ c then some x else none⟩)

/-- 型定義の節：`(type_def? line_end)*` -/
inductive TypesP : List Tok → List (String × TypeDoc) → Prop where
  | nil : TypesP [] []
  | blank (le rest : List Tok) (ts : List (String × TypeDoc)) :
      LineEnd le → TypesP rest ts → TypesP (le ++ rest) ts
  | def (d le rest : List Tok) (t : String × TypeDoc) (ts : List (String × TypeDoc)) :
      TypeDefP d t → LineEnd le → TypesP rest ts → TypesP (d ++ le ++ rest) (t :: ts)

/-- ルートの節：`(field? line_end)* (field? comment?)`。最後の行は、改行がなくてよい。 -/
inductive RootP : List Tok → List Entry → Prop where
  | lines (ts : List Tok) (es : List Entry) : LinesP ts es → RootP ts es
  | last (a f : List Tok) (es : List Entry) (e : Entry) :
      LinesP a es → FieldP f e → RootP (a ++ f) (es ++ [e])
  | lastComment (a f : List Tok) (es : List Entry) (e : Entry) :
      LinesP a es → FieldP f e → RootP (a ++ f ++ [.comment]) (es ++ [e])
  | onlyComment (a : List Tok) (es : List Entry) :
      LinesP a es → RootP (a ++ [.comment]) es

/-- ルートのフィールドの項目を、文書のフィールドにする。 -/
def Entry.toField : Entry → String × FieldDoc
  | (m, n, c, x) =>
    (n, match m with
      | some .added => ⟨m, x, none⟩
      | some .removed => ⟨m, c, none⟩
      | some .changed => ⟨m, c, some x⟩
      | none => ⟨m, c, if x = c then none else some x⟩)

mutual
  /-- 型 `t` が、型名 `k` を参照している。 -/
  inductive RefIn : Ty → String → Prop where
    | ref (k : String) : RefIn (.ref k) k
    | arr (t : Ty) (k : String) : RefIn t k → RefIn (.arr t) k
    | obj (ps : Props) (k : String) : RefInProps ps k → RefIn (.obj ps) k

  inductive RefInProps : Props → String → Prop where
    | head (n : String) (t : Ty) (r : Props) (k : String) : RefIn t k → RefInProps (.cons n t r) k
    | tail (n : String) (t : Ty) (r : Props) (k : String) : RefInProps r k → RefInProps (.cons n t r) k
end

/-- 文書の、すべての型参照が、定義された型を指す。 -/
def Doc.RefsDefined (d : Doc) : Prop :=
  (∀ n t k, (n, t) ∈ d.types → (RefInProps t.body k ∨ (∃ x, t.nxt = some x ∧ RefInProps x k)) →
      k ∈ d.types.map (·.1)) ∧
  (∀ n f k, (n, f) ∈ d.fields → (RefIn f.cur k ∨ (∃ x, f.nxt = some x ∧ RefIn x k)) →
      k ∈ d.types.map (·.1))

/-- 文書：型定義の節とルートの節に分かれ、型の名前もフィールドの名前も重複せず、型参照は定義された型を指す。 -/
inductive DocP : List Tok → Doc → Prop where
  | mk (t1 t2 : List Tok) (types : List (String × TypeDoc)) (es : List Entry) :
      TypesP t1 types → RootP t2 es →
      (types.map (·.1)).Nodup → (es.map (·.2.1)).Nodup →
      Doc.RefsDefined ⟨types, es.map Entry.toField⟩ →
      DocP (t1 ++ t2) ⟨types, es.map Entry.toField⟩
  /-- ファイルの最後が、改行のない型定義（`contract_file ::= type_section type_def comment?`）。 -/
  | endsWithType (t1 d : List Tok) (types : List (String × TypeDoc)) (t : String × TypeDoc) :
      TypesP t1 types → TypeDefP d t →
      ((types ++ [t]).map (·.1)).Nodup →
      Doc.RefsDefined ⟨types ++ [t], []⟩ →
      DocP (t1 ++ d) ⟨types ++ [t], []⟩
  | endsWithTypeComment (t1 d : List Tok) (types : List (String × TypeDoc)) (t : String × TypeDoc) :
      TypesP t1 types → TypeDefP d t →
      ((types ++ [t]).map (·.1)).Nodup →
      Doc.RefsDefined ⟨types ++ [t], []⟩ →
      DocP (t1 ++ d ++ [.comment]) ⟨types ++ [t], []⟩

end Natsuzora.Contract
