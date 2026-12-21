/-! 仕様の型（`spec/spec.md` §3、§6、`spec/bnf.md`）。

`Spec/` の定義は、定義だけを置く。定理も、実装の関数も使わない。import は `Natsuzora.Spec.*` だけに限る
（`check_spec.rb` が検査する）。人が `spec.md`、`bnf.md` と見比べて読む範囲は、このディレクトリである。 -/

namespace Natsuzora

/-- spec.md §6 の6分類。`ReservedWordError` は `parse` に含まれる。 -/
inductive Error where
  | parse
  | undefinedVariable
  | type
  | shadowing
  | include
  /-- 出力の文脈で、変数展開を出力できない（§4.7）。 -/
  | context
  deriving Repr, DecidableEq

/-- 評価の結果。 -/
inductive Outcome where
  | ok (output : String)
  | error (e : Error)
  deriving Repr, DecidableEq

/-- 入力データの値。JSON から読み込んだ直後の形で、§3.2 が禁じる値（整数とみなせない
浮動小数点数）も `float` として表せる。検査は `Value.valid` が行う。 -/
inductive Value where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | float
  | str (s : String)
  | arr (xs : List Value)
  | obj (kvs : List (String × Value))
  deriving Inhabited

/-- 字句の結果。`inner` は、タグの両端の `-`（trim 指定）を除いた内側。 -/
inductive Tok where
  | text (s : String)
  | tag (ltrim rtrim : Bool) (inner : List Char)
  deriving Repr, DecidableEq

/-- trim を適用したあとの要素。コメントは捨てられている。 -/
inductive Item where
  | text (s : String)
  | tag (inner : List Char)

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
  | include (name : String) (args : List (String × Path))

inductive Node where
  | text (s : String)
  | var (p : Path) (m : Modifier)
  | unsecure (p : Path)
  | ifN (p : Path) (thenB : List Node) (elseB : Option (List Node))
  | unlessN (p : Path) (body : List Node)
  | eachN (p : Path) (name : String) (body : List Node)
  | includeN (name : String) (args : List (String × Path))
  deriving Repr

structure Env where
  root : List (String × Value)
  /-- ローカルスコープ。内側が先頭。 -/
  scopes : List (List (String × Value)) := []

end Natsuzora
