import Natsuzora.Parser

/-! `spec/bnf.md` の文法を、構文解析器とは独立に、Lean の関係として書く。

構文解析器（`Parser.lean`）が書いてある手順と、この文法が一致することが、`Proofs` の定理である。
この文法を `bnf.md` と見比べて読むのが、証明の意味を保証する人の作業になる。

文字の分類（`isWs`、`isAlpha`、`isIdChar`）と予約語の一覧（`reserved`）は、構文解析器と共有する。
`bnf.md` の次の規則に対応する。

| bnf.md | この文法 |
|--------|----------|
| `WS ::= (" " \| "\t" \| "\r" \| "\n")+`（(4)） | `IsWsPlus`、`IsWsOpt` |
| `IDENT`（(5)）と予約語（追加制約の (5)） | `IsIdent` |
| `PATH`（(6)） | `PathGram` |
| `MODIFIER`（(6.1)） | `ModGram` |
| `NAME`（(7)） | `NameGram` |
| `VAR`（2.2） | `TagGram.var` |
| `IF_OPEN`、`ELSE_OPEN`、`IF_CLOSE`（2.3） | `TagGram.ifOpen`、`elseTag`、`ifClose` |
| `UNLESS_OPEN`、`UNLESS_CLOSE`（2.4） | `TagGram.unlessOpen`、`unlessClose` |
| `EACH_OPEN`、`EACH_CLOSE`（2.5） | `TagGram.eachOpen`、`eachClose` |
| `UNSECURE_EXPR`（2.6） | `TagGram.unsecure` |
| `INCLUDE`、`INCLUDE_ARGS`、`INCLUDE_ARG`（2.7）と、引数の重複の禁止（追加制約の (3)） | `TagGram.include`、`ArgsGram`、`ArgGram` |

タグの両端の `{[`、`-`、`]}`、コメント、デリミタエスケープは字句解析の仕事なので、
ここでは扱わない。入力は、両端を外したタグの内側の文字列である。 -/

namespace Natsuzora

/-- `WS?`：空白だけの列（空を含む）。 -/
def IsWsOpt (w : List Char) : Prop := ∀ c ∈ w, isWs c = true

/-- `WS+`：空でない空白だけの列。 -/
def IsWsPlus (w : List Char) : Prop := w ≠ [] ∧ IsWsOpt w

/-- `IDENT`：英字で始まり、英数字と `_` が続き、予約語でない。 -/
def IsIdent (cs : List Char) : Prop :=
  (∃ c r, cs = c :: r ∧ isAlpha c = true ∧ ∀ x ∈ r, isIdChar x = true) ∧
  String.ofList cs ∉ reserved

/-- `PATH ::= IDENT ("." IDENT)*`。木の側の値は、識別子の列。 -/
inductive PathGram : List Char → Path → Prop where
  | one (s : List Char) : IsIdent s → PathGram s [String.ofList s]
  | cons (s r : List Char) (p : Path) :
      IsIdent s → PathGram r p → PathGram (s ++ '.' :: r) (String.ofList s :: p)

/-- `MODIFIER ::= "?" | "!"`、または省略。 -/
inductive ModGram : List Char → Modifier → Prop where
  | none : ModGram [] .none
  | nullable : ModGram ['?'] .nullable
  | required : ModGram ['!'] .required

/-- `NAME ::= "/" IDENT ("/" IDENT)*`。`cons` の `r` は、残りの `("/" IDENT)*` を含む名前（`/` で始まる）。 -/
inductive NameGram : List Char → Prop where
  | one (s : List Char) : IsIdent s → NameGram ('/' :: s)
  | cons (s r : List Char) : IsIdent s → NameGram r → NameGram ('/' :: s ++ r)

/-- `INCLUDE_ARG ::= IDENT WS? "=" WS? PATH`。 -/
inductive ArgGram : List Char → String × Path → Prop where
  | mk (k w1 w2 pc : List Char) (p : Path) :
      IsIdent k → IsWsOpt w1 → IsWsOpt w2 → PathGram pc p →
      ArgGram (k ++ w1 ++ '=' :: (w2 ++ pc)) (String.ofList k, p)

/-- `(WS+ INCLUDE_ARG)*`。 -/
inductive ArgsGram : List Char → List (String × Path) → Prop where
  | nil : ArgsGram [] []
  | cons (w a r : List Char) (kv : String × Path) (kvs : List (String × Path)) :
      IsWsPlus w → ArgGram a kv → ArgsGram r kvs → ArgsGram (w ++ a ++ r) (kv :: kvs)

/-- タグの内側の文字列と、そのタグの対応（`Parser.lean` の `Tag`）。 -/
inductive TagGram : List Char → Tag → Prop where
  /-- `VAR ::= WS? PATH MODIFIER? WS?` -/
  | var (w1 pc mc w2 : List Char) (p : Path) (m : Modifier) :
      IsWsOpt w1 → PathGram pc p → ModGram mc m → IsWsOpt w2 →
      TagGram (w1 ++ pc ++ mc ++ w2) (.var p m)
  /-- `UNSECURE_EXPR ::= "!" "unsecure" WS+ PATH WS?` -/
  | unsecure (w1 pc w2 : List Char) (p : Path) :
      IsWsPlus w1 → PathGram pc p → IsWsOpt w2 →
      TagGram ('!' :: "unsecure".toList ++ w1 ++ pc ++ w2) (.unsecure p)
  /-- `IF_OPEN ::= "#" WS? "if" WS+ PATH WS?` -/
  | ifOpen (w1 w2 pc w3 : List Char) (p : Path) :
      IsWsOpt w1 → IsWsPlus w2 → PathGram pc p → IsWsOpt w3 →
      TagGram ('#' :: w1 ++ "if".toList ++ w2 ++ pc ++ w3) (.ifOpen p)
  /-- `ELSE_OPEN ::= "#" WS? "else" WS?` -/
  | elseTag (w1 w2 : List Char) :
      IsWsOpt w1 → IsWsOpt w2 →
      TagGram ('#' :: w1 ++ "else".toList ++ w2) .elseTag
  /-- `IF_CLOSE ::= "/" WS? "if" WS?` -/
  | ifClose (w1 w2 : List Char) :
      IsWsOpt w1 → IsWsOpt w2 →
      TagGram ('/' :: w1 ++ "if".toList ++ w2) .ifClose
  /-- `UNLESS_OPEN ::= "#" WS? "unless" WS+ PATH WS?` -/
  | unlessOpen (w1 w2 pc w3 : List Char) (p : Path) :
      IsWsOpt w1 → IsWsPlus w2 → PathGram pc p → IsWsOpt w3 →
      TagGram ('#' :: w1 ++ "unless".toList ++ w2 ++ pc ++ w3) (.unlessOpen p)
  /-- `UNLESS_CLOSE ::= "/" WS? "unless" WS?` -/
  | unlessClose (w1 w2 : List Char) :
      IsWsOpt w1 → IsWsOpt w2 →
      TagGram ('/' :: w1 ++ "unless".toList ++ w2) .unlessClose
  /-- `EACH_OPEN ::= "#" WS? "each" WS+ PATH WS+ "as" WS+ IDENT WS?` -/
  | eachOpen (w1 w2 pc w3 w4 ic w5 : List Char) (p : Path) :
      IsWsOpt w1 → IsWsPlus w2 → PathGram pc p → IsWsPlus w3 → IsWsPlus w4 →
      IsIdent ic → IsWsOpt w5 →
      TagGram ('#' :: w1 ++ "each".toList ++ w2 ++ pc ++ w3 ++ "as".toList ++ w4 ++ ic ++ w5)
        (.eachOpen p (String.ofList ic))
  /-- `EACH_CLOSE ::= "/" WS? "each" WS?` -/
  | eachClose (w1 w2 : List Char) :
      IsWsOpt w1 → IsWsOpt w2 →
      TagGram ('/' :: w1 ++ "each".toList ++ w2) .eachClose
  /-- `INCLUDE ::= "!" "include" WS+ NAME INCLUDE_ARGS? WS?`。同じ引数名は二つ書けない。 -/
  | include (w1 nc ac w2 : List Char) (args : List (String × Path)) :
      IsWsPlus w1 → NameGram nc → ArgsGram ac args → (args.map Prod.fst).Nodup → IsWsOpt w2 →
      TagGram ('!' :: "include".toList ++ w1 ++ nc ++ ac ++ w2) (.include (String.ofList nc) args)

end Natsuzora
