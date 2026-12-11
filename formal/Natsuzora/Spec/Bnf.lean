import Natsuzora.Spec.Types
import Natsuzora.Spec.Grammar
import Natsuzora.Spec.Lex

/-! `spec/bnf.md` の文法（字句規則と構文規則）を、Lean の値として書く。

`bnf.md` の文法ブロックは、この値から `gen_bnf.rb` が書き出す（`bnfdoc` を実行ファイルとして使う）。
文法は、文字の列についての文脈自由文法で、次の演算子で書く。

| 記法 | 意味 |
|------|------|
| `"abc"`、`"a".."z"` | 文字列、文字の範囲 |
| `A B`、`A \| B`、`A?`、`A*`、`A+` | 連接、選択、省略可、0 回以上、1 回以上 |
| `A - NAME` | `A` に合う文字列のうち、規則 `NAME`（語の選択）が表す語を除く |
| `NOT_CONTAINING("s")` | 文字列 `s` を含まない任意の文字列（空を含む） |

文脈自由文法で書けない制約（引数名の重複の禁止）は、`Bnf.constraints` に文で書く。 -/

namespace Natsuzora

/-- 文法の式。 -/
inductive Ex where
  | lit (s : String)
  | range (lo hi : Char)
  | ref (name : String)
  | seq (es : List Ex)
  | alt (es : List Ex)
  | opt (e : Ex)
  | star (e : Ex)
  | plus (e : Ex)
  /-- `e` に合う文字列のうち、規則 `rule`（語の選択）が表す語を除く。 -/
  | minus (e : Ex) (rule : String)
  /-- 文字列 `s` を含まない任意の文字列。 -/
  | notContaining (s : String)

/-- 規則：名前、式、注（空でなければ、`bnf.md` の規則の右に書く）。 -/
structure Rule where
  name : String
  body : Ex
  note : String := ""

namespace Bnf

def t (s : String) : Ex := .lit s
def r (n : String) : Ex := .ref n
def s (es : List Ex) : Ex := .seq es
def a (es : List Ex) : Ex := .alt es

/-- 文法のすべての規則。`bnf.md` の規則の順に並べる。 -/
def rules : List Rule := [
  -- (1) 予約記号
  ⟨"OPEN", t "{[", ""⟩, ⟨"CLOSE", t "]}", ""⟩, ⟨"HASH", t "#", ""⟩, ⟨"SLASH", t "/", ""⟩,
  ⟨"EQUAL", t "=", ""⟩, ⟨"EXCLAIM", t "!", ""⟩, ⟨"PERCENT", t "%", ""⟩, ⟨"DASH", t "-", ""⟩,
  ⟨"DOT", t ".", ""⟩, ⟨"QUESTION", t "?", ""⟩, ⟨"LBRACE", t "{", ""⟩,
  -- (2) キーワード、(3) 特殊キーワード
  ⟨"KW_IF", t "if", ""⟩, ⟨"KW_UNLESS", t "unless", ""⟩, ⟨"KW_EACH", t "each", ""⟩,
  ⟨"KW_AS", t "as", ""⟩, ⟨"KW_IN", t "in", ""⟩, ⟨"KW_OF", t "of", ""⟩, ⟨"KW_ELSE", t "else", ""⟩,
  ⟨"KW_TRUE", t "true", ""⟩, ⟨"KW_FALSE", t "false", ""⟩, ⟨"KW_NULL", t "null", ""⟩,
  ⟨"KW_UNSECURE", t "unsecure", ""⟩, ⟨"KW_INCLUDE", t "include", ""⟩,
  ⟨"RESERVED", a [r "KW_IF", r "KW_UNLESS", r "KW_ELSE", r "KW_EACH", r "KW_AS", r "KW_IN", r "KW_OF",
    r "KW_UNSECURE", r "KW_TRUE", r "KW_FALSE", r "KW_NULL", r "KW_INCLUDE"], "予約語。識別子にできない"⟩,
  -- (4) 空白
  ⟨"WS", .plus (a [t " ", t "\t", t "\r", t "\n"]), ""⟩,
  -- (5) 識別子
  ⟨"IDENT_START", a [.range 'A' 'Z', .range 'a' 'z'], ""⟩,
  ⟨"IDENT_CONT", a [r "IDENT_START", .range '0' '9', t "_"], ""⟩,
  ⟨"IDENT", .minus (s [r "IDENT_START", .star (r "IDENT_CONT")]) "RESERVED", "予約語は識別子にできない"⟩,
  -- (6) 変数パス、(6.1) 修飾子
  ⟨"PATH", s [r "IDENT", .star (s [r "DOT", r "IDENT"])], ""⟩,
  ⟨"MODIFIER", a [r "QUESTION", r "EXCLAIM"], ""⟩,
  -- (7) include 名。セグメントは、予約語でもよい
  ⟨"NAME_SEGMENT", s [r "IDENT_START", .star (r "IDENT_CONT")], "予約語でもよい"⟩,
  ⟨"NAME", s [r "SLASH", r "NAME_SEGMENT", .star (s [r "SLASH", r "NAME_SEGMENT"])], ""⟩,
  -- (8) テキスト、(9) タグ開閉
  ⟨"TEXT", .notContaining "{[", "`{[` は、デリミタエスケープとしてだけ現れる"⟩,
  ⟨"TAG_OPEN", s [r "OPEN", .opt (r "DASH")], ""⟩,
  ⟨"TAG_CLOSE", s [.opt (r "DASH"), r "CLOSE"], ""⟩,
  -- 2.1 ルート
  ⟨"TEMPLATE", r "NODES", ""⟩,
  ⟨"NODES", s [.opt (r "TEXT"), .star (s [r "TAG_NODE", .opt (r "TEXT")])], "テキストは続けて並ばない"⟩,
  ⟨"TAG_NODE", a [r "VAR_NODE", r "IF_BLOCK", r "UNLESS_BLOCK", r "EACH_BLOCK", r "UNSECURE_OUTPUT",
    r "INCLUDE_NODE", r "COMMENT", r "DELIMITER_ESCAPE"], ""⟩,
  -- 2.2 変数展開
  ⟨"VAR_NODE", s [r "TAG_OPEN", r "VAR", r "TAG_CLOSE"], ""⟩,
  ⟨"VAR", s [.opt (r "WS"), r "PATH", .opt (r "MODIFIER"), .opt (r "WS")], ""⟩,
  -- 2.3 if ブロック
  ⟨"IF_BLOCK", s [r "IF_OPEN", r "NODES", .opt (r "IF_ELSE_PART"), r "IF_CLOSE"], ""⟩,
  ⟨"IF_OPEN", s [r "TAG_OPEN", r "HASH", .opt (r "WS"), r "KW_IF", .plus (r "WS"), r "EXPR", .opt (r "WS"),
    r "TAG_CLOSE"], ""⟩,
  ⟨"IF_CLOSE", s [r "TAG_OPEN", r "SLASH", .opt (r "WS"), r "KW_IF", .opt (r "WS"), r "TAG_CLOSE"], ""⟩,
  ⟨"IF_ELSE_PART", s [r "ELSE_OPEN", r "NODES"], ""⟩,
  ⟨"ELSE_OPEN", s [r "TAG_OPEN", r "HASH", .opt (r "WS"), r "KW_ELSE", .opt (r "WS"), r "TAG_CLOSE"], ""⟩,
  -- 2.4 unless ブロック
  ⟨"UNLESS_BLOCK", s [r "UNLESS_OPEN", r "NODES", r "UNLESS_CLOSE"], ""⟩,
  ⟨"UNLESS_OPEN", s [r "TAG_OPEN", r "HASH", .opt (r "WS"), r "KW_UNLESS", .plus (r "WS"), r "EXPR",
    .opt (r "WS"), r "TAG_CLOSE"], ""⟩,
  ⟨"UNLESS_CLOSE", s [r "TAG_OPEN", r "SLASH", .opt (r "WS"), r "KW_UNLESS", .opt (r "WS"), r "TAG_CLOSE"], ""⟩,
  -- 2.5 each ブロック
  ⟨"EACH_BLOCK", s [r "EACH_OPEN", r "NODES", r "EACH_CLOSE"], ""⟩,
  ⟨"EACH_OPEN", s [r "TAG_OPEN", r "HASH", .opt (r "WS"), r "KW_EACH", .plus (r "WS"), r "EXPR",
    .plus (r "WS"), r "KW_AS", .plus (r "WS"), r "IDENT", .opt (r "WS"), r "TAG_CLOSE"], ""⟩,
  ⟨"EACH_CLOSE", s [r "TAG_OPEN", r "SLASH", .opt (r "WS"), r "KW_EACH", .opt (r "WS"), r "TAG_CLOSE"], ""⟩,
  -- 2.6 unsecure 出力
  ⟨"UNSECURE_OUTPUT", s [r "TAG_OPEN", r "UNSECURE_EXPR", r "TAG_CLOSE"], ""⟩,
  ⟨"UNSECURE_EXPR", s [r "EXCLAIM", r "KW_UNSECURE", .plus (r "WS"), r "PATH", .opt (r "WS")], ""⟩,
  -- 2.7 include
  ⟨"INCLUDE_NODE", s [r "TAG_OPEN", r "INCLUDE", r "TAG_CLOSE"], ""⟩,
  ⟨"INCLUDE", s [r "EXCLAIM", r "KW_INCLUDE", .plus (r "WS"), r "NAME", .opt (r "INCLUDE_ARGS"), .opt (r "WS")], ""⟩,
  ⟨"INCLUDE_ARGS", .plus (s [.plus (r "WS"), r "INCLUDE_ARG"]), "引数名は重複できない（`constraints`）"⟩,
  ⟨"INCLUDE_ARG", s [r "IDENT", .opt (r "WS"), r "EQUAL", .opt (r "WS"), r "PATH"], ""⟩,
  -- 2.8 コメント、2.9 デリミタエスケープ
  ⟨"COMMENT", s [r "TAG_OPEN", r "PERCENT", r "COMMENT_CONTENT", r "TAG_CLOSE"], ""⟩,
  ⟨"COMMENT_CONTENT", .notContaining "]}", "`]}` の直前の `-` は、内容でなく TAG_CLOSE の一部として読む"⟩,
  ⟨"DELIMITER_ESCAPE", s [r "OPEN", r "LBRACE", r "CLOSE"], ""⟩,
  -- 2.10 式
  ⟨"EXPR", r "PATH", ""⟩
]

/-- 文脈自由文法で書けない制約。 -/
def constraints : List String := [
  "同一の INCLUDE の INCLUDE_ARGS の中で、INCLUDE_ARG の IDENT（引数名）は重複しない"
]

/-- 規則を名前で引く。 -/
def lookup (n : String) : Option Ex :=
  (rules.find? (fun x => x.name == n)).map Rule.body

/-- `minus` が除く語：規則が、語（またはその名前）の選択であるとき、その語の一覧。 -/
def words (e : Ex) : List String :=
  let one : Ex → Option String := fun
    | .lit w => some w
    | .ref n => match lookup n with
      | some (.lit w) => some w
      | _ => none
    | _ => none
  match e with
  | .alt es => es.filterMap one
  | other => (one other).toList

end Bnf

/-- 文字列 `w` が、式 `e` に合う。 -/
inductive Matches : Ex → List Char → Prop where
  | lit (w : String) : Matches (.lit w) w.toList
  | range (lo hi c : Char) : lo ≤ c → c ≤ hi → Matches (.range lo hi) [c]
  | ref (n : String) (e : Ex) (w : List Char) :
      Bnf.lookup n = some e → Matches e w → Matches (.ref n) w
  | seq_nil : Matches (.seq []) []
  | seq_cons (e : Ex) (es : List Ex) (w1 w2 : List Char) :
      Matches e w1 → Matches (.seq es) w2 → Matches (.seq (e :: es)) (w1 ++ w2)
  | alt (es : List Ex) (e : Ex) (w : List Char) : e ∈ es → Matches e w → Matches (.alt es) w
  | opt_none (e : Ex) : Matches (.opt e) []
  | opt_some (e : Ex) (w : List Char) : Matches e w → Matches (.opt e) w
  | star_nil (e : Ex) : Matches (.star e) []
  | star_cons (e : Ex) (w1 w2 : List Char) : Matches e w1 → Matches (.star e) w2 →
      Matches (.star e) (w1 ++ w2)
  | plus (e : Ex) (w1 w2 : List Char) : Matches e w1 → Matches (.star e) w2 →
      Matches (.plus e) (w1 ++ w2)
  | minus (e : Ex) (rule : String) (w : List Char) (body : Ex) :
      Matches e w → Bnf.lookup rule = some body → String.ofList w ∉ Bnf.words body →
      Matches (.minus e rule) w
  | notContaining (s : String) (w : List Char) :
      (∀ p q, w ≠ p ++ s.toList ++ q) → Matches (.notContaining s) w

/-- 入力が、文法の `TEMPLATE` に合う（引数名の重複の禁止 `Bnf.constraints` を除く）。 -/
def BnfAccepts (src : String) : Prop := Matches (.ref "TEMPLATE") src.toList

/-- `include` のタグの内側の形：`!include`、空白、名前、引数、空白。引数名の重複の禁止（`bnf.md` の追加制約 (3)）は
含まない。 -/
def IncludeShape (m : List Char) (name : String) (args : List (String × Path)) : Prop :=
  ∃ (w1 nc ac w2 : List Char), m = '!' :: "include".toList ++ w1 ++ nc ++ ac ++ w2 ∧
    IsWsPlus w1 ∧ NameGram nc ∧ ArgsGram ac args ∧ IsWsOpt w2 ∧ name = String.ofList nc

/-- 追加制約 (3)：入力のどの `include` も、引数名が重複しない（`bnf.md` の文法の外の制約）。 -/
def ArgsDistinct (src : String) : Prop :=
  ∀ toks : List Tok, WFToks toks → unlex toks = src.toList →
    ∀ (l r : Bool) (m : List Char), Tok.tag l r m ∈ toks →
      ∀ (name : String) (args : List (String × Path)), IncludeShape m name args →
        (args.map Prod.fst).Nodup

/-- 文法（`TEMPLATE`）と、文法の外の制約（`ArgsDistinct`）の両方に合う。 -/
def BnfValid (src : String) : Prop := BnfAccepts src ∧ ArgsDistinct src

end Natsuzora
