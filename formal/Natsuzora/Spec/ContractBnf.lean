import Natsuzora.Spec.Bnf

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
