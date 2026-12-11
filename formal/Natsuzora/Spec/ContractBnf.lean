import Natsuzora.Spec.Bnf
import Natsuzora.Spec.ContractTypes

/-! `spec/contract-bnf.md` の文法を、Lean の値として書く。

`contract-bnf.md` の文法ブロックは、この値から `gen_bnf.rb` が書き出す（`bnfdoc contract-show`）。
文法の式は、Natsuzora 本体（`Spec/Bnf.lean`）と同じ `Ex` である。

空白（スペースとタブ）は、トークンの区切りで、文法には書かない（`contract-bnf.md`、「字句規則」）。
文法は、トークンの並びと行の構造だけを表し、フィールド名の重複と、未定義の型の参照の禁止（`spec/contract.md`）は、
文脈自由文法で書けないので、文法には含めない。 -/

namespace Natsuzora.Contract.Bnf

open Natsuzora Natsuzora.Bnf

/-- 文法のすべての規則。`contract-bnf.md` の規則の順に並べる。 -/
def contractRules : List Rule := [
  ⟨"contract_file", a [s [r "type_section", r "root_section"], s [r "type_section", r "type_def", .opt (r "comment")]], ""⟩,
  ⟨"type_section", .star (s [.opt (r "type_def"), r "line_end"]), ""⟩,
  ⟨"root_section", s [.star (s [.opt (r "field"), r "line_end"]), s [.opt (r "field"), .opt (r "comment")]], ""⟩,
  ⟨"type_def", s [.opt (r "add_remove_marker"), t "type", r "type_name", r "block"], ""⟩,
  ⟨"field_list", .star (s [.opt (r "field"), r "line_end"]), ""⟩,
  ⟨"field", a [s [.opt (r "add_remove_marker"), r "field_name", a [r "block", s [t ":", r "type"]]], r "changed_field"], ""⟩,
  ⟨"changed_field", s [t "*", r "field_name", t ":", r "type", t "->", r "type"], "型変更は `*` のときだけ"⟩,
  ⟨"block", s [t "{", .opt (s [r "line_end", r "field_list"]), t "}"], ""⟩,
  ⟨"type", a [r "array_type", r "scalar_type", r "type_name"], ""⟩,
  ⟨"array_type", s [t "[]", a [r "block", r "scalar_type", r "type_name"]], ""⟩,
  ⟨"scalar_type", s [r "builtin_type", .opt (r "modifier")], ""⟩,
  ⟨"builtin_type", a [t "string", t "integer", t "bool", t "scalar"], ""⟩,
  ⟨"modifier", a [t "?", t "!"], ""⟩,
  ⟨"add_remove_marker", a [t "+", t "-"], ""⟩,
  ⟨"type_name", s [r "upper_letter", .star (a [r "letter", r "digit", t "_"])], ""⟩,
  ⟨"field_name", s [r "lower_letter", .star (a [r "letter", r "digit", t "_"])], ""⟩,
  ⟨"line_end", s [.opt (r "comment"), r "newline"], ""⟩,
  ⟨"comment", s [t "#", .notContaining "\n"], ""⟩,
  ⟨"newline", a [t "\n", t "\r\n"], ""⟩,
  ⟨"upper_letter", .range 'A' 'Z', ""⟩,
  ⟨"lower_letter", .range 'a' 'z', ""⟩,
  ⟨"letter", a [r "upper_letter", r "lower_letter"], ""⟩,
  ⟨"digit", .range '0' '9', ""⟩
]

end Natsuzora.Contract.Bnf

namespace Natsuzora.Contract.Bnf

open Natsuzora Natsuzora.Bnf

/-- トークンの規則：文法の中で、1 つのトークンとして読む規則。字句規則は `Spec/ContractLex.lean`。 -/
def isTokRule (n : String) : Bool :=
  n == "type_name" || n == "field_name" || n == "comment" || n == "newline"

/-- トークンの規則が読むトークン。 -/
inductive TokRule : String → Tok → Prop where
  | typeName (s : String) : TokRule "type_name" (.typeName s)
  | fieldName (s : String) : TokRule "field_name" (.ident s)
  | comment : TokRule "comment" .comment
  | newline : TokRule "newline" .newline

/-- 文字列の終端記号が表すトークンの列。`type` と組み込み型の名前は、識別子のトークン。 -/
def litToks : String → List Tok
  | "{" => [.lbrace]
  | "}" => [.rbrace]
  | "[]" => [.lbracket, .rbracket]
  | "->" => [.arrow]
  | ":" => [.colon]
  | "+" => [.plus]
  | "-" => [.minus]
  | "*" => [.star]
  | "?" => [.question]
  | "!" => [.excl]
  | w => [.ident w]

/-- 文法の値の、トークンの列についての意味。規則 `n` は、トークンの規則なら 1 つのトークン、そうでなければ本体。 -/
def lookupRule (n : String) : Option Ex :=
  (contractRules.find? (fun x => x.name == n)).map Rule.body

inductive MatchesT : Ex → List Tok → Prop where
  | lit (w : String) : MatchesT (.lit w) (litToks w)
  | tok (n : String) (t : Tok) : TokRule n t → MatchesT (.ref n) [t]
  | ref (n : String) (e : Ex) (w : List Tok) :
      isTokRule n = false → lookupRule n = some e → MatchesT e w → MatchesT (.ref n) w
  | seq_nil : MatchesT (.seq []) []
  | seq_cons (e : Ex) (es : List Ex) (w1 w2 : List Tok) :
      MatchesT e w1 → MatchesT (.seq es) w2 → MatchesT (.seq (e :: es)) (w1 ++ w2)
  | alt (es : List Ex) (e : Ex) (w : List Tok) : e ∈ es → MatchesT e w → MatchesT (.alt es) w
  | opt_none (e : Ex) : MatchesT (.opt e) []
  | opt_some (e : Ex) (w : List Tok) : MatchesT e w → MatchesT (.opt e) w
  | star_nil (e : Ex) : MatchesT (.star e) []
  | star_cons (e : Ex) (w1 w2 : List Tok) : MatchesT e w1 → MatchesT (.star e) w2 → MatchesT (.star e) (w1 ++ w2)
  | plus (e : Ex) (w1 w2 : List Tok) : MatchesT e w1 → MatchesT (.star e) w2 → MatchesT (.plus e) (w1 ++ w2)

end Natsuzora.Contract.Bnf
