import Natsuzora.Spec.ContractParse

/-! Natsuzora Contract の構文を、重複と未定義の型の制約なしで書いた関係。

`Spec/ContractParse.lean` の関係と同じ形で、`Fold` の名前の重複の条件（`FoldR`）と、文書の名前の重複と
型参照の条件を、導出の条件にしない。代わりに、最後の添字に、その導出が満たすべき条件を、命題として集める
（`cl`：ブロックごとの名前の重複がない、型の名前とフィールドの名前の重複がない、型参照が定義済み）。

`DocP ts d` は、ちょうど、`cl` が成り立つ `DocR ts d cl` である（`ContractCleanProofs.lean`）。
文法の言語は、構文の形（`DocS`）で、`cl` を問わず `DocR` の導出を持つ。 -/

namespace Natsuzora.Contract

/-- 項目の列の畳み込み。名前の重複は問わない。 -/
inductive FoldR : List Entry → Props → Props → Prop where
  | nil : FoldR [] .nil .nil
  | cons (m : Option Marker) (n : String) (a b : Ty) (es : List Entry) (c x : Props) :
      FoldR es c x →
      FoldR ((m, n, a, b) :: es)
        (if m = some .added then c else .cons n a c)
        (if m = some .removed then x else .cons n b x)

/-- 項目の名前に重複がない。 -/
def NamesNodup (es : List Entry) : Prop := (es.map (·.2.1)).Nodup

mutual
  inductive TypeR : List Tok → Ty → Ty → Prop → Prop where
    | scalar (ts : List Tok) (t : Ty) : ScalarP ts t → TypeR ts t t True
    | ref (n : String) : TypeR [.typeName n] (.ref n) (.ref n) True
    | arrScalar (ts : List Tok) (t : Ty) :
        ScalarP ts t → TypeR (.lbracket :: .rbracket :: ts) (.arr t) (.arr t) True
    | arrRef (n : String) : TypeR [.lbracket, .rbracket, .typeName n] (.arr (.ref n)) (.arr (.ref n)) True
    | arrBlock (ts : List Tok) (es : List Entry) (c x : Props) (cb : Prop) :
        BlockR ts es cb → FoldR es c x →
        TypeR (.lbracket :: .rbracket :: ts) (.arr (.obj c)) (.arr (.obj x)) (cb ∧ NamesNodup es)

  inductive FieldR : List Tok → Entry → Prop → Prop where
    | typ (m : Option Marker) (n : String) (ts : List Tok) (c x : Ty) (cl : Prop) :
        m ≠ some .changed → TypeR ts c x cl →
        FieldR (markToks m ++ .ident n :: .colon :: ts) (m, n, c, x) cl
    | change (n : String) (t1 t2 : List Tok) (c c' x x' : Ty) (cl1 cl2 : Prop) :
        TypeR t1 c c' cl1 → TypeR t2 x' x cl2 →
        FieldR (.star :: .ident n :: .colon :: t1 ++ .arrow :: t2) (some .changed, n, c, x) (cl1 ∧ cl2)
    | block (m : Option Marker) (n : String) (ts : List Tok) (es : List Entry) (c x : Props) (cb : Prop) :
        m ≠ some .changed → BlockR ts es cb → FoldR es c x →
        FieldR (markToks m ++ .ident n :: ts) (m, n, .obj c, .obj x) (cb ∧ NamesNodup es)

  inductive BlockR : List Tok → List Entry → Prop → Prop where
    | empty : BlockR [.lbrace, .rbrace] [] True
    | body (le ts : List Tok) (es : List Entry) (cl : Prop) :
        LineEnd le → LinesR ts es cl → BlockR (.lbrace :: le ++ ts ++ [.rbrace]) es cl

  inductive LinesR : List Tok → List Entry → Prop → Prop where
    | nil : LinesR [] [] True
    | blank (le rest : List Tok) (es : List Entry) (cl : Prop) :
        LineEnd le → LinesR rest es cl → LinesR (le ++ rest) es cl
    | field (f le rest : List Tok) (e : Entry) (es : List Entry) (cf cl : Prop) :
        FieldR f e cf → LineEnd le → LinesR rest es cl → LinesR (f ++ le ++ rest) (e :: es) (cf ∧ cl)
end

inductive TypeDefR : List Tok → String × TypeDoc → Prop → Prop where
  | mk (m : Option Marker) (n : String) (bs : List Tok) (es : List Entry) (c x : Props) (cb : Prop) :
      m ≠ some .changed → BlockR bs es cb → FoldR es c x →
      TypeDefR (markToks m ++ .ident "type" :: .typeName n :: bs)
        (n, ⟨m, if m = some .added then x else c, if m = none ∧ x ≠ c then some x else none⟩)
        (cb ∧ NamesNodup es)

inductive TypesR : List Tok → List (String × TypeDoc) → Prop → Prop where
  | nil : TypesR [] [] True
  | blank (le rest : List Tok) (ts : List (String × TypeDoc)) (cl : Prop) :
      LineEnd le → TypesR rest ts cl → TypesR (le ++ rest) ts cl
  | def (d le rest : List Tok) (t : String × TypeDoc) (ts : List (String × TypeDoc)) (cd cl : Prop) :
      TypeDefR d t cd → LineEnd le → TypesR rest ts cl → TypesR (d ++ le ++ rest) (t :: ts) (cd ∧ cl)

inductive RootR : List Tok → List Entry → Prop → Prop where
  | lines (ts : List Tok) (es : List Entry) (cl : Prop) : LinesR ts es cl → RootR ts es cl
  | last (a f : List Tok) (es : List Entry) (e : Entry) (cl cf : Prop) :
      LinesR a es cl → FieldR f e cf → RootR (a ++ f) (es ++ [e]) (cl ∧ cf)
  | lastComment (a f : List Tok) (es : List Entry) (e : Entry) (cl cf : Prop) :
      LinesR a es cl → FieldR f e cf → RootR (a ++ f ++ [.comment]) (es ++ [e]) (cl ∧ cf)
  | onlyComment (a : List Tok) (es : List Entry) (cl : Prop) :
      LinesR a es cl → RootR (a ++ [.comment]) es cl

/-- 文書。最後の添字は、重複がなく、型参照が定義済みであるという条件。 -/
inductive DocR : List Tok → Doc → Prop → Prop where
  | mk (t1 t2 : List Tok) (types : List (String × TypeDoc)) (es : List Entry) (c1 c2 : Prop) :
      TypesR t1 types c1 → RootR t2 es c2 →
      DocR (t1 ++ t2) ⟨types, es.map Entry.toField⟩
        (c1 ∧ c2 ∧ (types.map (·.1)).Nodup ∧ NamesNodup es ∧ Doc.RefsDefined ⟨types, es.map Entry.toField⟩)
  | endsWithType (t1 d : List Tok) (types : List (String × TypeDoc)) (t : String × TypeDoc) (c1 cd : Prop) :
      TypesR t1 types c1 → TypeDefR d t cd →
      DocR (t1 ++ d) ⟨types ++ [t], []⟩
        (c1 ∧ cd ∧ ((types ++ [t]).map (·.1)).Nodup ∧ Doc.RefsDefined ⟨types ++ [t], []⟩)
  | endsWithTypeComment (t1 d : List Tok) (types : List (String × TypeDoc)) (t : String × TypeDoc) (c1 cd : Prop) :
      TypesR t1 types c1 → TypeDefR d t cd →
      DocR (t1 ++ d ++ [.comment]) ⟨types ++ [t], []⟩
        (c1 ∧ cd ∧ ((types ++ [t]).map (·.1)).Nodup ∧ Doc.RefsDefined ⟨types ++ [t], []⟩)

end Natsuzora.Contract
