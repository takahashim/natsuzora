import Natsuzora.Spec.Types
import Natsuzora.Spec.Chars

/-! `spec/bnf.md` の構文規則（2.1〜2.7、追加制約）を、関係として書く。

タグの両端の `{[`、`-`、`]}`、コメント、デリミタエスケープは字句規則（`Spec/Lex.lean`）の仕事なので、
ここでは扱わない。入力は、両端を外したタグの内側の文字列である。

項目の列（テキストとタグ）のレベルの文法で、`bnf.md` の文字のレベルの文法（`Spec/Bnf.lean`）とは別の定義である。 -/

namespace Natsuzora

/-- `WS?`：空白だけの列（空を含む）。 -/
def IsWsOpt (w : List Char) : Prop := ∀ c ∈ w, isWs c = true

/-- `WS+`：空でない空白だけの列。 -/
def IsWsPlus (w : List Char) : Prop := w ≠ [] ∧ IsWsOpt w

/-- `NAME_SEGMENT`：英字で始まり、英数字と `_` が続く。予約語でもよい。 -/
def IsNameSeg (cs : List Char) : Prop :=
  ∃ c r, cs = c :: r ∧ isAlpha c = true ∧ ∀ x ∈ r, isIdChar x = true

/-- `IDENT`：`NAME_SEGMENT` のうち、予約語でないもの。 -/
def IsIdent (cs : List Char) : Prop :=
  IsNameSeg cs ∧ String.ofList cs ∉ reserved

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

/-- `NAME ::= "/" NAME_SEGMENT ("/" NAME_SEGMENT)*`。`cons` の `r` は、残りの `("/" IDENT)*` を含む名前（`/` で始まる）。 -/
inductive NameGram : List Char → Prop where
  | one (s : List Char) : IsNameSeg s → NameGram ('/' :: s)
  | cons (s r : List Char) : IsNameSeg s → NameGram r → NameGram ('/' :: s ++ r)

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

inductive Derives : List Item → List Node → Prop where
  /-- `TEMPLATE ::= NODES` の、空の場合。 -/
  | nil : Derives [] []
  /-- `NODES` のテキスト（`TEXT`） -/
  | text (s : String) (rest : List Item) (ns : List Node) :
      Derives rest ns → Derives (Item.text s :: rest) (Node.text s :: ns)
  /-- `TAG_NODE ::= VAR_NODE` -/
  | var (inner : List Char) (p : Path) (m : Modifier) (rest : List Item) (ns : List Node) :
      TagGram inner (.var p m) → Derives rest ns →
      Derives (Item.tag inner :: rest) (Node.var p m :: ns)
  /-- `TAG_NODE ::= UNSECURE_OUTPUT` -/
  | unsecure (inner : List Char) (p : Path) (rest : List Item) (ns : List Node) :
      TagGram inner (.unsecure p) → Derives rest ns →
      Derives (Item.tag inner :: rest) (Node.unsecure p :: ns)
  /-- `TAG_NODE ::= INCLUDE_NODE` -/
  | include (inner : List Char) (name : String) (args : List (String × Path))
      (rest : List Item) (ns : List Node) :
      TagGram inner (.include name args) → Derives rest ns →
      Derives (Item.tag inner :: rest) (Node.includeN name args :: ns)
  /-- `IF_BLOCK ::= IF_OPEN NODES IF_CLOSE` -/
  | ifBlock (oi ci : List Char) (p : Path) (body rest : List Item) (nb ns : List Node) :
      TagGram oi (.ifOpen p) → Derives body nb → TagGram ci .ifClose → Derives rest ns →
      Derives (Item.tag oi :: (body ++ Item.tag ci :: rest)) (Node.ifN p nb none :: ns)
  /-- `IF_BLOCK ::= IF_OPEN NODES ELSE_OPEN NODES IF_CLOSE` -/
  | ifElse (oi ei ci : List Char) (p : Path) (b1 b2 rest : List Item) (n1 n2 ns : List Node) :
      TagGram oi (.ifOpen p) → Derives b1 n1 → TagGram ei .elseTag → Derives b2 n2 →
      TagGram ci .ifClose → Derives rest ns →
      Derives (Item.tag oi :: (b1 ++ Item.tag ei :: (b2 ++ Item.tag ci :: rest)))
        (Node.ifN p n1 (some n2) :: ns)
  /-- `UNLESS_BLOCK ::= UNLESS_OPEN NODES UNLESS_CLOSE` -/
  | unlessBlock (oi ci : List Char) (p : Path) (body rest : List Item) (nb ns : List Node) :
      TagGram oi (.unlessOpen p) → Derives body nb → TagGram ci .unlessClose → Derives rest ns →
      Derives (Item.tag oi :: (body ++ Item.tag ci :: rest)) (Node.unlessN p nb :: ns)
  /-- `EACH_BLOCK ::= EACH_OPEN NODES EACH_CLOSE` -/
  | eachBlock (oi ci : List Char) (p : Path) (name : String) (body rest : List Item)
      (nb ns : List Node) :
      TagGram oi (.eachOpen p name) → Derives body nb → TagGram ci .eachClose → Derives rest ns →
      Derives (Item.tag oi :: (body ++ Item.tag ci :: rest)) (Node.eachN p name nb :: ns)

end Natsuzora
