import Natsuzora.Spec.ContractParse

/-! Natsuzora Contract の構文の形だけ（`Spec/ContractParse.lean` から、型と項目の畳み込みと、重複と未定義の型の制約を除いたもの）。

`spec/contract-bnf.md` の文法は、文脈自由文法なので、この形だけの関係が表す言語と一致する（`ContractBnfProofs.lean`）。
`Spec/ContractParse.lean` の関係の導出は、すべて、ここの関係の導出になる（`DocP.toS`）。 -/

namespace Natsuzora.Contract

mutual
  inductive TypeS : List Tok → Prop where
    | scalar (ts : List Tok) (t : Ty) : ScalarP ts t → TypeS ts
    | ref (n : String) : TypeS [.typeName n]
    | arrScalar (ts : List Tok) (t : Ty) : ScalarP ts t → TypeS (.lbracket :: .rbracket :: ts)
    | arrRef (n : String) : TypeS [.lbracket, .rbracket, .typeName n]
    | arrBlock (ts : List Tok) : BlockS ts → TypeS (.lbracket :: .rbracket :: ts)

  inductive FieldS : List Tok → Prop where
    | typ (m : Option Marker) (n : String) (ts : List Tok) :
        m ≠ some .changed → TypeS ts → FieldS (markToks m ++ .ident n :: .colon :: ts)
    | change (n : String) (t1 t2 : List Tok) :
        TypeS t1 → TypeS t2 → FieldS (.star :: .ident n :: .colon :: t1 ++ .arrow :: t2)
    | block (m : Option Marker) (n : String) (ts : List Tok) :
        m ≠ some .changed → BlockS ts → FieldS (markToks m ++ .ident n :: ts)

  inductive BlockS : List Tok → Prop where
    | empty : BlockS [.lbrace, .rbrace]
    | body (le ts : List Tok) : LineEnd le → LinesS ts → BlockS (.lbrace :: le ++ ts ++ [.rbrace])

  inductive LinesS : List Tok → Prop where
    | nil : LinesS []
    | blank (le rest : List Tok) : LineEnd le → LinesS rest → LinesS (le ++ rest)
    | field (f le rest : List Tok) : FieldS f → LineEnd le → LinesS rest → LinesS (f ++ le ++ rest)
end

inductive TypeDefS : List Tok → Prop where
  | mk (m : Option Marker) (n : String) (bs : List Tok) :
      m ≠ some .changed → BlockS bs → TypeDefS (markToks m ++ .ident "type" :: .typeName n :: bs)

inductive TypesS : List Tok → Prop where
  | nil : TypesS []
  | blank (le rest : List Tok) : LineEnd le → TypesS rest → TypesS (le ++ rest)
  | def (d le rest : List Tok) : TypeDefS d → LineEnd le → TypesS rest → TypesS (d ++ le ++ rest)

inductive RootS : List Tok → Prop where
  | lines (ts : List Tok) : LinesS ts → RootS ts
  | last (a f : List Tok) : LinesS a → FieldS f → RootS (a ++ f)
  | lastComment (a f : List Tok) : LinesS a → FieldS f → RootS (a ++ f ++ [.comment])
  | onlyComment (a : List Tok) : LinesS a → RootS (a ++ [.comment])

inductive DocS : List Tok → Prop where
  | mk (t1 t2 : List Tok) : TypesS t1 → RootS t2 → DocS (t1 ++ t2)
  | endsWithType (t1 d : List Tok) : TypesS t1 → TypeDefS d → DocS (t1 ++ d)
  | endsWithTypeComment (t1 d : List Tok) : TypesS t1 → TypeDefS d → DocS (t1 ++ d ++ [.comment])

end Natsuzora.Contract
