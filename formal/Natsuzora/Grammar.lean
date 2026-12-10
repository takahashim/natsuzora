import Natsuzora.Spec.Grammar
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
| `TEMPLATE`、`NODES`、`TAG_NODE`（2.1）、`IF_BLOCK`（2.3）、`UNLESS_BLOCK`（2.4）、`EACH_BLOCK`（2.5）、ブロックの対応（追加制約の (1)） | `Derives` |

タグの両端の `{[`、`-`、`]}`、コメント、デリミタエスケープは字句解析の仕事なので、
ここでは扱わない。入力は、両端を外したタグの内側の文字列である。 -/

namespace Natsuzora

/-! ### 項目の列と節点の列

字句解析と trim のあと、入力は項目（`Item`）の列で、テキストか、タグの内側の文字列である。
`Derives items nodes` は、`bnf.md` の `TEMPLATE ::= NODES` に従って、項目の列が節点の列に
なることを表す。ブロックは、開きタグ、本文（`NODES`）、閉じタグの形で、開きと閉じの種類は
一致しなければならない（追加制約の (1)）。`if` は、本文の途中に `else` を 1 つだけ持てる。

どの規則も、最後に残りの項目（`rest`）を持つ。これで、項目の列を前から読んだときの形になる。 -/

end Natsuzora
