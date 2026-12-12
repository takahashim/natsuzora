import Natsuzora.Spec.ContractBnf
import Natsuzora.Spec.ContractSyntax

/-! 文法の値（`Spec/ContractBnf.lean`）が表す言語と、構文の形（`Spec/ContractSyntax.lean`）の一致。

`Spec/ContractParse.lean` の関係の導出は、構文の形の導出になる（`DocP.toS`）。したがって、文法の言語は、
仕様（`DocP`）の言語から、重複と未定義の型の制約を除いたものである。 -/

namespace Natsuzora.Contract

open _root_.Natsuzora.Contract.Bnf

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ### `MatchesT` の逆転 -/

theorem matchesT_lit {s : String} {w : List Tok} : MatchesT (.lit s) w ↔ w = litToks s := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact MatchesT.lit s

theorem matchesT_tok {n : String} (hn : isTokRule n = true) {w : List Tok} :
    MatchesT (.ref n) w ↔ ∃ t, w = [t] ∧ TokRule n t := by
  constructor
  · intro h
    cases h with
    | tok _ t ht => exact ⟨t, rfl, ht⟩
    | ref _ e _ hf _ _ => rw [hn] at hf; cases hf
  · rintro ⟨t, rfl, ht⟩; exact MatchesT.tok n t ht

theorem matchesT_rule {n : String} {e : Ex} (hn : isTokRule n = false) (hl : lookupRule n = some e) {w : List Tok} :
    MatchesT (.ref n) w ↔ MatchesT e w := by
  constructor
  · intro h
    cases h with
    | tok _ t ht => cases ht <;> simp [isTokRule] at hn
    | ref _ e' _ _ hl' hm => rw [hl] at hl'; cases hl'; exact hm
  · intro hm; exact MatchesT.ref n e w hn hl hm

theorem matchesT_opt {e : Ex} {w : List Tok} : MatchesT (.opt e) w ↔ w = [] ∨ MatchesT e w := by
  constructor
  · intro h; cases h with
    | opt_none => exact .inl rfl
    | opt_some _ _ hm => exact .inr hm
  · rintro (rfl | hm)
    · exact MatchesT.opt_none e
    · exact MatchesT.opt_some e w hm

theorem matchesT_alt {es : List Ex} {w : List Tok} : MatchesT (.alt es) w ↔ ∃ e ∈ es, MatchesT e w := by
  constructor
  · intro h; cases h with | alt _ e _ hm h => exact ⟨e, hm, h⟩
  · rintro ⟨e, hm, h⟩; exact MatchesT.alt es e w hm h

theorem matchesT_seq_nil {w : List Tok} : MatchesT (.seq []) w ↔ w = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact MatchesT.seq_nil

theorem matchesT_seq_cons {e : Ex} {es : List Ex} {w : List Tok} :
    MatchesT (.seq (e :: es)) w ↔ ∃ w1 w2, w = w1 ++ w2 ∧ MatchesT e w1 ∧ MatchesT (.seq es) w2 := by
  constructor
  · intro h; cases h with | seq_cons _ _ w1 w2 h1 h2 => exact ⟨w1, w2, rfl, h1, h2⟩
  · rintro ⟨w1, w2, rfl, h1, h2⟩; exact MatchesT.seq_cons e es w1 w2 h1 h2

theorem matchesT_star {e : Ex} {w : List Tok} :
    MatchesT (.star e) w ↔ w = [] ∨ ∃ w1 w2, w = w1 ++ w2 ∧ MatchesT e w1 ∧ MatchesT (.star e) w2 := by
  constructor
  · intro h; cases h with
    | star_nil => exact .inl rfl
    | star_cons _ w1 w2 h1 h2 => exact .inr ⟨w1, w2, rfl, h1, h2⟩
  · rintro (rfl | ⟨w1, w2, rfl, h1, h2⟩)
    · exact MatchesT.star_nil e
    · exact MatchesT.star_cons e w1 w2 h1 h2

theorem matchesT_plus {e : Ex} {w : List Tok} :
    MatchesT (.plus e) w ↔ ∃ w1 w2, w = w1 ++ w2 ∧ MatchesT e w1 ∧ MatchesT (.star e) w2 := by
  constructor
  · intro h; cases h with | plus _ w1 w2 h1 h2 => exact ⟨w1, w2, rfl, h1, h2⟩
  · rintro ⟨w1, w2, rfl, h1, h2⟩; exact MatchesT.plus e w1 w2 h1 h2

theorem tokRule_inv {n : String} {t : Tok} (h : TokRule n t) :
    (n = "type_name" ∧ ∃ s, t = .typeName s) ∨ (n = "field_name" ∧ ∃ s, t = .ident s) ∨
    (n = "comment" ∧ t = .comment) ∨ (n = "newline" ∧ t = .newline) := by
  cases h with
  | typeName s => exact .inl ⟨rfl, s, rfl⟩
  | fieldName s => exact .inr (.inl ⟨rfl, s, rfl⟩)
  | comment => exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  | newline => exact .inr (.inr (.inr ⟨rfl, rfl⟩))

theorem tokRule_comment {t : Tok} (h : TokRule "comment" t) : t = .comment := by
  rcases tokRule_inv h with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, e⟩ | ⟨e, _⟩
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  · exact e
  · exact absurd e (by decide)

theorem tokRule_newline {t : Tok} (h : TokRule "newline" t) : t = .newline := by
  rcases tokRule_inv h with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, e⟩
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  · exact e

theorem tokRule_typeName {t : Tok} (h : TokRule "type_name" t) : ∃ s, t = .typeName s := by
  rcases tokRule_inv h with ⟨_, e⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · exact e
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  · exact absurd e (by decide)

theorem tokRule_fieldName {t : Tok} (h : TokRule "field_name" t) : ∃ s, t = .ident s := by
  rcases tokRule_inv h with ⟨e, _⟩ | ⟨_, e⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · exact absurd e (by decide)
  · exact e
  · exact absurd e (by decide)
  · exact absurd e (by decide)

/-! ### 葉の規則 -/

theorem lookup_line_end : lookupRule "line_end" = some (.seq [.opt (.ref "comment"), .ref "newline"]) := by rfl
theorem lookup_modifier : lookupRule "modifier" = some (.alt [.lit "?", .lit "!"]) := by rfl

theorem line_end_iff {w : List Tok} : MatchesT (.ref "line_end") w ↔ LineEnd w := by
  rw [matchesT_rule (by decide) lookup_line_end]
  simp only [matchesT_seq_cons, matchesT_seq_nil, matchesT_opt, matchesT_tok (n := "comment") (by decide),
    matchesT_tok (n := "newline") (by decide)]
  constructor
  · rintro ⟨w1, w2, rfl, h1, w3, w4, rfl, ⟨t, rfl, ht⟩, rfl⟩
    rw [tokRule_newline ht]
    rcases h1 with rfl | ⟨t', rfl, ht'⟩
    · exact .nl
    · rw [tokRule_comment ht']; exact .cm
  · intro h
    cases h
    · exact ⟨[], [.newline], rfl, .inl rfl, [.newline], [], rfl, ⟨.newline, rfl, .newline⟩, rfl⟩
    · exact ⟨[.comment], [.newline], rfl, .inr ⟨.comment, rfl, .comment⟩, [.newline], [], rfl, ⟨.newline, rfl, .newline⟩, rfl⟩


theorem lookup_builtin_type : lookupRule "builtin_type" =
    some (.alt [.lit "string", .lit "integer", .lit "bool", .lit "scalar"]) := by rfl
theorem lookup_scalar_type : lookupRule "scalar_type" =
    some (.seq [.ref "builtin_type", .opt (.ref "modifier")]) := by rfl
theorem lookup_add_remove_marker : lookupRule "add_remove_marker" = some (.alt [.lit "+", .lit "-"]) := by rfl

theorem builtin_iff {w : List Tok} : MatchesT (.ref "builtin_type") w ↔ ∃ n s, w = [.ident n] ∧ Builtin n s := by
  rw [matchesT_rule (by decide) lookup_builtin_type, matchesT_alt]
  constructor
  · rintro ⟨e, hm, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> rw [matchesT_lit] at h
    · exact ⟨"string", .string, h, .string⟩
    · exact ⟨"integer", .integer, h, .integer⟩
    · exact ⟨"bool", .bool, h, .bool⟩
    · exact ⟨"scalar", .scalar, h, .scalar⟩
  · rintro ⟨n, sc, rfl, h⟩
    cases h
    · exact ⟨.lit "string", by simp, matchesT_lit.mpr rfl⟩
    · exact ⟨.lit "integer", by simp, matchesT_lit.mpr rfl⟩
    · exact ⟨.lit "bool", by simp, matchesT_lit.mpr rfl⟩
    · exact ⟨.lit "scalar", by simp, matchesT_lit.mpr rfl⟩

theorem modifier_iff {w : List Tok} : MatchesT (.ref "modifier") w ↔ w = [.question] ∨ w = [.excl] := by
  rw [matchesT_rule (by decide) lookup_modifier, matchesT_alt]
  constructor
  · rintro ⟨e, hm, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> rw [matchesT_lit] at h
    · exact .inl h
    · exact .inr h
  · rintro (rfl | rfl)
    · exact ⟨.lit "?", by simp, matchesT_lit.mpr rfl⟩
    · exact ⟨.lit "!", by simp, matchesT_lit.mpr rfl⟩

theorem marker_iff {w : List Tok} : MatchesT (.ref "add_remove_marker") w ↔ w = [.plus] ∨ w = [.minus] := by
  rw [matchesT_rule (by decide) lookup_add_remove_marker, matchesT_alt]
  constructor
  · rintro ⟨e, hm, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> rw [matchesT_lit] at h
    · exact .inl h
    · exact .inr h
  · rintro (rfl | rfl)
    · exact ⟨.lit "+", by simp, matchesT_lit.mpr rfl⟩
    · exact ⟨.lit "-", by simp, matchesT_lit.mpr rfl⟩

theorem scalar_type_iff {w : List Tok} : MatchesT (.ref "scalar_type") w ↔ ∃ t, ScalarP w t := by
  rw [matchesT_rule (by decide) lookup_scalar_type]
  simp only [matchesT_seq_cons, matchesT_seq_nil, matchesT_opt, builtin_iff, modifier_iff]
  constructor
  · rintro ⟨w1, w2, rfl, ⟨n, sc, rfl, hb⟩, w3, w4, rfl, h2, rfl⟩
    rcases h2 with rfl | h2
    · exact ⟨_, .mk n sc [] .none hb .none⟩
    · rcases h2 with rfl | rfl
      · exact ⟨_, .mk n sc [.question] .nullable hb .nullable⟩
      · exact ⟨_, .mk n sc [.excl] .required hb .required⟩
  · rintro ⟨t, h⟩
    cases h with
    | mk n sc mt m hb hm =>
      cases hm
      · exact ⟨[.ident n], [], by simp, ⟨n, sc, rfl, hb⟩, [], [], rfl, .inl rfl, rfl⟩
      · exact ⟨[.ident n], [.question], rfl, ⟨n, sc, rfl, hb⟩, [.question], [], by simp, .inr (.inl rfl), rfl⟩
      · exact ⟨[.ident n], [.excl], rfl, ⟨n, sc, rfl, hb⟩, [.excl], [], by simp, .inr (.inr rfl), rfl⟩


/-! ### 再帰する規則の展開 -/

/-- `field_list` の本体：`(field? line_end)*` -/
abbrev LS : Ex := .star (.seq [.opt (.ref "field"), .ref "line_end"])

theorem lookup_field_list : lookupRule "field_list" = some LS := by rfl
theorem lookup_block : lookupRule "block" = some (.seq [.lit "{", .opt (.seq [.ref "line_end", .ref "field_list"]), .lit "}"]) := by rfl
theorem lookup_type : lookupRule "type" = some (.alt [.ref "array_type", .ref "scalar_type", .ref "type_name"]) := by rfl
theorem lookup_array_type : lookupRule "array_type" =
    some (.seq [.lit "[]", .alt [.ref "block", .ref "scalar_type", .ref "type_name"]]) := by rfl
theorem lookup_field : lookupRule "field" = some (.alt
    [.seq [.opt (.ref "add_remove_marker"), .ref "field_name", .alt [.ref "block", .seq [.lit ":", .ref "type"]]],
     .ref "changed_field"]) := by rfl
theorem lookup_changed_field : lookupRule "changed_field" =
    some (.seq [.lit "*", .ref "field_name", .lit ":", .ref "type", .lit "->", .ref "type"]) := by rfl

theorem litT {s : String} {w : List Tok} : MatchesT (.lit s) w ↔ w = litToks s := matchesT_lit

theorem item_intro {w1 le : List Tok} (h1 : MatchesT (.opt (.ref "field")) w1) (hle : LineEnd le) :
    MatchesT (.seq [.opt (.ref "field"), .ref "line_end"]) (w1 ++ le) := by
  have h2 := MatchesT.seq_cons (.ref "line_end") [] le [] (line_end_iff.mpr hle) MatchesT.seq_nil
  rw [List.append_nil] at h2
  exact MatchesT.seq_cons _ _ w1 le h1 h2

theorem ls_unfold {w : List Tok} : MatchesT LS w ↔ w = [] ∨ (∃ le rest, w = le ++ rest ∧ LineEnd le ∧ MatchesT LS rest) ∨
    (∃ f le rest, w = f ++ le ++ rest ∧ MatchesT (.ref "field") f ∧ LineEnd le ∧ MatchesT LS rest) := by
  rw [matchesT_star]
  constructor
  · rintro (h | ⟨w1, w2, rfl, h1, h2⟩)
    · exact .inl h
    · right
      rw [matchesT_seq_cons] at h1
      obtain ⟨a, b, rfl, ha, hb⟩ := h1
      rw [matchesT_seq_cons] at hb
      obtain ⟨c, d, rfl, hc, hd⟩ := hb
      rw [matchesT_seq_nil] at hd
      subst hd
      rw [matchesT_opt] at ha
      rcases ha with rfl | ha
      · exact .inl ⟨c, w2, by simp, line_end_iff.mp hc, h2⟩
      · exact .inr ⟨a, c, w2, by simp, ha, line_end_iff.mp hc, h2⟩
  · rintro (h | ⟨le, rest, rfl, hle, hr⟩ | ⟨f, le, rest, rfl, hf, hle, hr⟩)
    · exact .inl h
    · refine .inr ⟨le, rest, rfl, ?_, hr⟩
      simpa using item_intro (matchesT_opt.mpr (.inl rfl)) hle
    · refine .inr ⟨f ++ le, rest, by simp, ?_, hr⟩
      exact item_intro (matchesT_opt.mpr (.inr hf)) hle


theorem lit_lbrace {w : List Tok} : MatchesT (.lit "{") w ↔ w = [.lbrace] := matchesT_lit
theorem lit_rbrace {w : List Tok} : MatchesT (.lit "}") w ↔ w = [.rbrace] := matchesT_lit
theorem lit_colon {w : List Tok} : MatchesT (.lit ":") w ↔ w = [.colon] := matchesT_lit
theorem lit_star {w : List Tok} : MatchesT (.lit "*") w ↔ w = [.star] := matchesT_lit
theorem lit_arrow {w : List Tok} : MatchesT (.lit "->") w ↔ w = [.arrow] := matchesT_lit
theorem lit_brackets {w : List Tok} : MatchesT (.lit "[]") w ↔ w = [.lbracket, .rbracket] := matchesT_lit

theorem block_unfold {w : List Tok} : MatchesT (.ref "block") w ↔ w = [.lbrace, .rbrace] ∨
    ∃ le fl, w = .lbrace :: le ++ fl ++ [.rbrace] ∧ LineEnd le ∧ MatchesT LS fl := by
  rw [matchesT_rule (by decide) lookup_block]
  simp only [matchesT_seq_cons, matchesT_seq_nil, lit_lbrace, lit_rbrace, matchesT_opt]
  constructor
  · rintro ⟨a, b, rfl, rfl, c, d, rfl, hc, e, f, rfl, rfl, rfl⟩
    rcases hc with rfl | ⟨x, y, rfl, hx, p, q, rfl, hp, rfl⟩
    · exact .inl rfl
    · right
      rw [matchesT_rule (by decide) lookup_field_list] at hp
      exact ⟨x, p, by simp, line_end_iff.mp hx, hp⟩
  · rintro (rfl | ⟨le, fl, rfl, hle, hfl⟩)
    · exact ⟨[.lbrace], [.rbrace], rfl, rfl, [], [.rbrace], rfl, .inl rfl, [.rbrace], [], rfl, rfl, rfl⟩
    · refine ⟨[.lbrace], le ++ fl ++ [.rbrace], by simp, rfl, le ++ fl, [.rbrace], by simp, .inr ⟨le, fl, rfl, line_end_iff.mpr hle, fl, [], by simp, ?_, rfl⟩, [.rbrace], [], by simp, rfl, rfl⟩
      rw [matchesT_rule (by decide) lookup_field_list]
      exact hfl


theorem typeName_iff {w : List Tok} : MatchesT (.ref "type_name") w ↔ ∃ s, w = [.typeName s] := by
  rw [matchesT_tok (by decide)]
  constructor
  · rintro ⟨t, rfl, ht⟩
    obtain ⟨s, rfl⟩ := tokRule_typeName ht
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩; exact ⟨_, rfl, .typeName s⟩

theorem fieldName_iff {w : List Tok} : MatchesT (.ref "field_name") w ↔ ∃ s, w = [.ident s] := by
  rw [matchesT_tok (by decide)]
  constructor
  · rintro ⟨t, rfl, ht⟩
    obtain ⟨s, rfl⟩ := tokRule_fieldName ht
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩; exact ⟨_, rfl, .fieldName s⟩

theorem array_unfold {w : List Tok} : MatchesT (.ref "array_type") w ↔ ∃ rest, w = .lbracket :: .rbracket :: rest ∧
    (MatchesT (.ref "block") rest ∨ (∃ t, ScalarP rest t) ∨ ∃ s, rest = [.typeName s]) := by
  rw [matchesT_rule (by decide) lookup_array_type]
  simp only [matchesT_seq_cons, matchesT_seq_nil, lit_brackets, matchesT_alt]
  constructor
  · rintro ⟨a, b, rfl, rfl, c, d, rfl, ⟨e, hm, h⟩, rfl⟩
    refine ⟨c, by simp, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact .inl h
    · exact .inr (.inl (scalar_type_iff.mp h))
    · exact .inr (.inr (typeName_iff.mp h))
  · rintro ⟨rest, rfl, h⟩
    refine ⟨[.lbracket, .rbracket], rest, rfl, rfl, rest, [], by simp, ?_, rfl⟩
    rcases h with h | h | h
    · exact ⟨.ref "block", by simp, h⟩
    · exact ⟨.ref "scalar_type", by simp, scalar_type_iff.mpr h⟩
    · exact ⟨.ref "type_name", by simp, typeName_iff.mpr h⟩

theorem type_unfold {w : List Tok} : MatchesT (.ref "type") w ↔ (∃ t, ScalarP w t) ∨ (∃ s, w = [.typeName s]) ∨
    ∃ rest, w = .lbracket :: .rbracket :: rest ∧
      (MatchesT (.ref "block") rest ∨ (∃ t, ScalarP rest t) ∨ ∃ s, rest = [.typeName s]) := by
  rw [matchesT_rule (by decide) lookup_type, matchesT_alt]
  constructor
  · rintro ⟨e, hm, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact .inr (.inr (array_unfold.mp h))
    · exact .inl (scalar_type_iff.mp h)
    · exact .inr (.inl (typeName_iff.mp h))
  · rintro (h | h | h)
    · exact ⟨.ref "scalar_type", by simp, scalar_type_iff.mpr h⟩
    · exact ⟨.ref "type_name", by simp, typeName_iff.mpr h⟩
    · exact ⟨.ref "array_type", by simp, array_unfold.mpr h⟩

theorem markerOpt_iff {w : List Tok} : MatchesT (.opt (.ref "add_remove_marker")) w ↔
    ∃ m, m ≠ some .changed ∧ w = markToks m := by
  rw [matchesT_opt, marker_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨none, by simp, rfl⟩
    · exact ⟨some .added, by simp, rfl⟩
    · exact ⟨some .removed, by simp, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    cases m with
    | none => exact .inl rfl
    | some m => cases m <;> simp [markToks] at hm ⊢


theorem typed_unfold {w : List Tok} : MatchesT (.alt [.ref "block", .seq [.lit ":", .ref "type"]]) w ↔
    MatchesT (.ref "block") w ∨ ∃ t, w = .colon :: t ∧ MatchesT (.ref "type") t := by
  rw [matchesT_alt]
  constructor
  · rintro ⟨e, hm, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact .inl h
    · right
      simp only [matchesT_seq_cons, matchesT_seq_nil, lit_colon] at h
      obtain ⟨a, b, rfl, rfl, c, d, rfl, hc, rfl⟩ := h
      exact ⟨c, by simp, hc⟩
  · rintro (h | ⟨t, rfl, ht⟩)
    · exact ⟨.ref "block", by simp, h⟩
    · refine ⟨.seq [.lit ":", .ref "type"], by simp, ?_⟩
      simp only [matchesT_seq_cons, matchesT_seq_nil, lit_colon]
      exact ⟨[.colon], t, rfl, rfl, t, [], by simp, ht, rfl⟩

theorem field_unfold {w : List Tok} : MatchesT (.ref "field") w ↔
    (∃ m n rest, m ≠ some .changed ∧ w = markToks m ++ .ident n :: rest ∧
      (MatchesT (.ref "block") rest ∨ ∃ t, rest = .colon :: t ∧ MatchesT (.ref "type") t)) ∨
    (∃ n t1 t2, w = .star :: .ident n :: .colon :: t1 ++ .arrow :: t2 ∧
      MatchesT (.ref "type") t1 ∧ MatchesT (.ref "type") t2) := by
  rw [matchesT_rule (by decide) lookup_field, matchesT_alt]
  constructor
  · rintro ⟨e, hm, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · left
      simp only [matchesT_seq_cons, matchesT_seq_nil] at h
      obtain ⟨a, b, rfl, ha, c, d, rfl, hc, e, f, rfl, he, rfl⟩ := h
      obtain ⟨m, hm, rfl⟩ := markerOpt_iff.mp ha
      obtain ⟨n, rfl⟩ := fieldName_iff.mp hc
      exact ⟨m, n, e, hm, by simp, typed_unfold.mp he⟩
    · right
      rw [matchesT_rule (by decide) lookup_changed_field] at h
      simp only [matchesT_seq_cons, matchesT_seq_nil, lit_star, lit_colon, lit_arrow] at h
      obtain ⟨a, b, rfl, rfl, c, d, rfl, hc, e, f, rfl, rfl, g, i, rfl, hg, j, k, rfl, rfl, l, o, rfl, hl, rfl⟩ := h
      obtain ⟨n, rfl⟩ := fieldName_iff.mp hc
      exact ⟨n, g, l, by simp, hg, hl⟩
  · rintro (⟨m, n, rest, hm, rfl, h⟩ | ⟨n, t1, t2, rfl, h1, h2⟩)
    · refine ⟨.seq [.opt (.ref "add_remove_marker"), .ref "field_name", .alt [.ref "block", .seq [.lit ":", .ref "type"]]], by simp, ?_⟩
      simp only [matchesT_seq_cons, matchesT_seq_nil]
      exact ⟨markToks m, .ident n :: rest, rfl, markerOpt_iff.mpr ⟨m, hm, rfl⟩, [.ident n], rest, rfl,
        fieldName_iff.mpr ⟨n, rfl⟩, rest, [], by simp, typed_unfold.mpr h, rfl⟩
    · refine ⟨.ref "changed_field", by simp, ?_⟩
      rw [matchesT_rule (by decide) lookup_changed_field]
      simp only [matchesT_seq_cons, matchesT_seq_nil, lit_star, lit_colon, lit_arrow]
      exact ⟨[.star], _, rfl, rfl, [.ident n], _, rfl, fieldName_iff.mpr ⟨n, rfl⟩, [.colon], _, rfl, rfl,
        t1, _, rfl, h1, [.arrow], _, rfl, rfl, t2, [], by simp, h2, rfl⟩


theorem lineEnd_len {le : List Tok} (h : LineEnd le) : 1 ≤ le.length := by
  cases h <;> simp

/-! ### 文法 → 構文の形 -/

theorem forward_all : ∀ n (ts : List Tok), ts.length = n →
    (MatchesT (.ref "type") ts → TypeS ts) ∧ (MatchesT (.ref "field") ts → FieldS ts) ∧
    (MatchesT (.ref "block") ts → BlockS ts) ∧ (MatchesT LS ts → LinesS ts) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro ts hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      rcases type_unfold.mp h with ⟨t, hs⟩ | ⟨s, rfl⟩ | ⟨rest, rfl, hr⟩
      · exact .scalar ts t hs
      · exact .ref s
      · rcases hr with hb | ⟨t, hs⟩ | ⟨s, rfl⟩
        · simp only [List.length_cons] at hn
          exact .arrBlock rest ((ih rest.length (by omega) rest rfl).2.2.1 hb)
        · exact .arrScalar rest t hs
        · exact .arrRef s
    · intro h
      rcases field_unfold.mp h with ⟨m, n', rest, hm, rfl, hr⟩ | ⟨n', t1, t2, rfl, h1, h2⟩
      · have hml : (markToks m ++ .ident n' :: rest).length = (markToks m).length + 1 + rest.length := by
          simp only [List.length_append, List.length_cons]; omega
        rcases hr with hb | ⟨t, rfl, ht⟩
        · exact .block m n' rest hm ((ih rest.length (by omega) rest rfl).2.2.1 hb)
        · have : t.length < n := by simp at hn; omega
          exact .typ m n' t hm ((ih t.length this t rfl).1 ht)
      · simp only [List.length_append, List.length_cons] at hn
        exact .change n' t1 t2 ((ih t1.length (by omega) t1 rfl).1 h1) ((ih t2.length (by omega) t2 rfl).1 h2)
    · intro h
      rcases block_unfold.mp h with rfl | ⟨le, fl, rfl, hle, hfl⟩
      · exact .empty
      · have := lineEnd_len hle
        simp only [List.length_append, List.length_cons] at hn
        exact .body le fl hle ((ih fl.length (by omega) fl rfl).2.2.2 hfl)
    · intro h
      rcases ls_unfold.mp h with rfl | ⟨le, rest, rfl, hle, hr⟩ | ⟨f, le, rest, rfl, hf, hle, hr⟩
      · exact .nil
      · have := lineEnd_len hle
        simp only [List.length_append] at hn
        exact .blank le rest hle ((ih rest.length (by omega) rest rfl).2.2.2 hr)
      · have := lineEnd_len hle
        simp only [List.length_append] at hn
        exact .field f le rest ((ih f.length (by omega) f rfl).2.1 hf) hle ((ih rest.length (by omega) rest rfl).2.2.2 hr)

/-! ### 構文の形 → 文法 -/

mutual
  theorem typeS_m : ∀ {ts : List Tok}, TypeS ts → MatchesT (.ref "type") ts
    | _, .scalar ts t hs => type_unfold.mpr (.inl ⟨t, hs⟩)
    | _, .ref n => type_unfold.mpr (.inr (.inl ⟨n, rfl⟩))
    | _, .arrScalar ts t hs => type_unfold.mpr (.inr (.inr ⟨ts, rfl, .inr (.inl ⟨t, hs⟩)⟩))
    | _, .arrRef n => type_unfold.mpr (.inr (.inr ⟨[.typeName n], rfl, .inr (.inr ⟨n, rfl⟩)⟩))
    | _, .arrBlock ts hb => type_unfold.mpr (.inr (.inr ⟨ts, rfl, .inl (blockS_m hb)⟩))

  theorem fieldS_m : ∀ {f : List Tok}, FieldS f → MatchesT (.ref "field") f
    | _, .typ m n ts hm ht =>
      field_unfold.mpr (.inl ⟨m, n, .colon :: ts, hm, rfl, .inr ⟨ts, rfl, typeS_m ht⟩⟩)
    | _, .change n t1 t2 h1 h2 => field_unfold.mpr (.inr ⟨n, t1, t2, rfl, typeS_m h1, typeS_m h2⟩)
    | _, .block m n ts hm hb => field_unfold.mpr (.inl ⟨m, n, ts, hm, rfl, .inl (blockS_m hb)⟩)

  theorem blockS_m : ∀ {ts : List Tok}, BlockS ts → MatchesT (.ref "block") ts
    | _, .empty => block_unfold.mpr (.inl rfl)
    | _, .body le ts hle hl => block_unfold.mpr (.inr ⟨le, ts, rfl, hle, linesS_m hl⟩)

  theorem linesS_m : ∀ {ts : List Tok}, LinesS ts → MatchesT LS ts
    | _, .nil => ls_unfold.mpr (.inl rfl)
    | _, .blank le rest hle hl => ls_unfold.mpr (.inr (.inl ⟨le, rest, rfl, hle, linesS_m hl⟩))
    | _, .field f le rest hf hle hl => ls_unfold.mpr (.inr (.inr ⟨f, le, rest, rfl, fieldS_m hf, hle, linesS_m hl⟩))
end

theorem type_iff {ts : List Tok} : MatchesT (.ref "type") ts ↔ TypeS ts :=
  ⟨(forward_all _ ts rfl).1, typeS_m⟩
theorem field_iff {ts : List Tok} : MatchesT (.ref "field") ts ↔ FieldS ts :=
  ⟨(forward_all _ ts rfl).2.1, fieldS_m⟩
theorem block_iff {ts : List Tok} : MatchesT (.ref "block") ts ↔ BlockS ts :=
  ⟨(forward_all _ ts rfl).2.2.1, blockS_m⟩
theorem lines_iff {ts : List Tok} : MatchesT LS ts ↔ LinesS ts :=
  ⟨(forward_all _ ts rfl).2.2.2, linesS_m⟩


/-! ### ファイル全体 -/

theorem lookup_type_def : lookupRule "type_def" =
    some (.seq [.opt (.ref "add_remove_marker"), .lit "type", .ref "type_name", .ref "block"]) := by rfl
theorem lookup_type_section : lookupRule "type_section" =
    some (.star (.seq [.opt (.ref "type_def"), .ref "line_end"])) := by rfl
theorem lookup_root_section : lookupRule "root_section" =
    some (.seq [LS, .seq [.opt (.ref "field"), .opt (.ref "comment")]]) := by rfl
theorem lookup_contract_file : lookupRule "contract_file" = some (.alt
    [.seq [.ref "type_section", .ref "root_section"],
     .seq [.ref "type_section", .ref "type_def", .opt (.ref "comment")]]) := by rfl

theorem lit_type {w : List Tok} : MatchesT (.lit "type") w ↔ w = [.ident "type"] := matchesT_lit

theorem typedef_iff {w : List Tok} : MatchesT (.ref "type_def") w ↔ TypeDefS w := by
  rw [matchesT_rule (by decide) lookup_type_def]
  simp only [matchesT_seq_cons, matchesT_seq_nil, lit_type]
  constructor
  · rintro ⟨a, b, rfl, ha, c, d, rfl, rfl, e, f, rfl, he, g, i, rfl, hg, rfl⟩
    obtain ⟨m, hm, rfl⟩ := markerOpt_iff.mp ha
    obtain ⟨n, rfl⟩ := typeName_iff.mp he
    have := TypeDefS.mk m n g hm (block_iff.mp hg)
    simpa using this
  · intro h
    cases h with
    | mk m n bs hm hb =>
      exact ⟨markToks m, _, rfl, markerOpt_iff.mpr ⟨m, hm, rfl⟩, [.ident "type"], _, rfl, rfl,
        [.typeName n], bs, rfl, typeName_iff.mpr ⟨n, rfl⟩, bs, [], by simp, block_iff.mpr hb, rfl⟩

theorem item_intro_x {x : String} {w1 le : List Tok} (h1 : MatchesT (.opt (.ref x)) w1) (hle : LineEnd le) :
    MatchesT (.seq [.opt (.ref x), .ref "line_end"]) (w1 ++ le) := by
  have h2 := MatchesT.seq_cons (.ref "line_end") [] le [] (line_end_iff.mpr hle) MatchesT.seq_nil
  rw [List.append_nil] at h2
  exact MatchesT.seq_cons _ _ w1 le h1 h2

theorem ts_unfold {w : List Tok} : MatchesT (.star (.seq [.opt (.ref "type_def"), .ref "line_end"])) w ↔
    w = [] ∨ (∃ le rest, w = le ++ rest ∧ LineEnd le ∧ MatchesT (.star (.seq [.opt (.ref "type_def"), .ref "line_end"])) rest) ∨
    (∃ d le rest, w = d ++ le ++ rest ∧ MatchesT (.ref "type_def") d ∧ LineEnd le ∧
      MatchesT (.star (.seq [.opt (.ref "type_def"), .ref "line_end"])) rest) := by
  rw [matchesT_star]
  constructor
  · rintro (h | ⟨w1, w2, rfl, h1, h2⟩)
    · exact .inl h
    · right
      rw [matchesT_seq_cons] at h1
      obtain ⟨a, b, rfl, ha, hb⟩ := h1
      rw [matchesT_seq_cons] at hb
      obtain ⟨c, d, rfl, hc, hd⟩ := hb
      rw [matchesT_seq_nil] at hd
      subst hd
      rw [matchesT_opt] at ha
      rcases ha with rfl | ha
      · exact .inl ⟨c, w2, by simp, line_end_iff.mp hc, h2⟩
      · exact .inr ⟨a, c, w2, by simp, ha, line_end_iff.mp hc, h2⟩
  · rintro (h | ⟨le, rest, rfl, hle, hr⟩ | ⟨d, le, rest, rfl, hd, hle, hr⟩)
    · exact .inl h
    · refine .inr ⟨le, rest, rfl, ?_, hr⟩
      simpa using item_intro_x (x := "type_def") (matchesT_opt.mpr (.inl rfl)) hle
    · exact .inr ⟨d ++ le, rest, by simp, item_intro_x (matchesT_opt.mpr (.inr hd)) hle, hr⟩

theorem types_forward : ∀ n (w : List Tok), w.length = n →
    MatchesT (.star (.seq [.opt (.ref "type_def"), .ref "line_end"])) w → TypesS w := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro w hn h
    rcases ts_unfold.mp h with rfl | ⟨le, rest, rfl, hle, hr⟩ | ⟨d, le, rest, rfl, hd, hle, hr⟩
    · exact .nil
    · have := lineEnd_len hle
      simp only [List.length_append] at hn
      exact .blank le rest hle (ih rest.length (by omega) rest rfl hr)
    · have := lineEnd_len hle
      simp only [List.length_append] at hn
      exact .def d le rest (typedef_iff.mp hd) hle (ih rest.length (by omega) rest rfl hr)

theorem types_backward {w : List Tok} (h : TypesS w) :
    MatchesT (.star (.seq [.opt (.ref "type_def"), .ref "line_end"])) w := by
  induction h with
  | nil => exact ts_unfold.mpr (.inl rfl)
  | blank le rest hle _ ih => exact ts_unfold.mpr (.inr (.inl ⟨le, rest, rfl, hle, ih⟩))
  | «def» d le rest hd hle _ ih =>
    exact ts_unfold.mpr (.inr (.inr ⟨d, le, rest, rfl, typedef_iff.mpr hd, hle, ih⟩))

theorem types_iff {w : List Tok} : MatchesT (.ref "type_section") w ↔ TypesS w := by
  rw [matchesT_rule (by decide) lookup_type_section]
  exact ⟨types_forward _ w rfl, types_backward⟩


theorem commentOpt_iff {w : List Tok} : MatchesT (.opt (.ref "comment")) w ↔ w = [] ∨ w = [.comment] := by
  rw [matchesT_opt, matchesT_tok (by decide)]
  constructor
  · rintro (h | ⟨t, rfl, ht⟩)
    · exact .inl h
    · rw [tokRule_comment ht]; exact .inr rfl
  · rintro (h | rfl)
    · exact .inl h
    · exact .inr ⟨.comment, rfl, .comment⟩

theorem inner_iff {w : List Tok} : MatchesT (.seq [.opt (.ref "field"), .opt (.ref "comment")]) w ↔
    w = [] ∨ FieldS w ∨ w = [.comment] ∨ (∃ f, w = f ++ [.comment] ∧ FieldS f) := by
  simp only [matchesT_seq_cons, matchesT_seq_nil, matchesT_opt (e := .ref "field"), commentOpt_iff]
  constructor
  · rintro ⟨p, q, rfl, hp, q1, q2, rfl, hq, rfl⟩
    rcases hp with rfl | hp
    · rcases hq with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr (.inl rfl))
    · rcases hq with rfl | rfl
      · exact .inr (.inl (by simpa using field_iff.mp hp))
      · exact .inr (.inr (.inr ⟨p, rfl, field_iff.mp hp⟩))
  · rintro (rfl | hf | rfl | ⟨f, rfl, hf⟩)
    · exact ⟨[], [], rfl, .inl rfl, [], [], rfl, .inl rfl, rfl⟩
    · exact ⟨w, [], by simp, .inr (field_iff.mpr hf), [], [], rfl, .inl rfl, rfl⟩
    · exact ⟨[], [.comment], rfl, .inl rfl, [.comment], [], rfl, .inr rfl, rfl⟩
    · exact ⟨f, [.comment], rfl, .inr (field_iff.mpr hf), [.comment], [], rfl, .inr rfl, rfl⟩

theorem root_iff {w : List Tok} : MatchesT (.ref "root_section") w ↔ RootS w := by
  rw [matchesT_rule (by decide) lookup_root_section, matchesT_seq_cons]
  constructor
  · rintro ⟨a, b, rfl, ha, hb⟩
    rw [matchesT_seq_cons] at hb
    obtain ⟨c, d, rfl, hc, hd⟩ := hb
    rw [matchesT_seq_nil] at hd
    subst hd
    rw [inner_iff] at hc
    have hL := lines_iff.mp ha
    rcases hc with rfl | hf | rfl | ⟨f, rfl, hf⟩
    · simpa using RootS.lines a hL
    · simpa using RootS.last a c hL hf
    · simpa using RootS.onlyComment a hL
    · simpa using RootS.lastComment a f hL hf
  · intro h
    have key : ∀ a c : List Tok, MatchesT LS a → MatchesT (.seq [.opt (.ref "field"), .opt (.ref "comment")]) c →
        ∃ w1 w2, a ++ c = w1 ++ w2 ∧ MatchesT LS w1 ∧ MatchesT (.seq [.seq [.opt (.ref "field"), .opt (.ref "comment")]]) w2 :=
      fun a c ha hc => ⟨a, c, rfl, ha, by
        rw [matchesT_seq_cons]
        exact ⟨c, [], by simp, hc, matchesT_seq_nil.mpr rfl⟩⟩
    cases h with
    | lines _ hL => simpa using key _ [] (lines_iff.mpr hL) (inner_iff.mpr (.inl rfl))
    | last a f hL hf => exact key a f (lines_iff.mpr hL) (inner_iff.mpr (.inr (.inl hf)))
    | lastComment a f hL hf =>
      simpa using key a (f ++ [.comment]) (lines_iff.mpr hL) (inner_iff.mpr (.inr (.inr (.inr ⟨f, rfl, hf⟩))))
    | onlyComment a hL => exact key a [.comment] (lines_iff.mpr hL) (inner_iff.mpr (.inr (.inr (.inl rfl))))

theorem file_iff {w : List Tok} : MatchesT (.ref "contract_file") w ↔ DocS w := by
  rw [matchesT_rule (by decide) lookup_contract_file, matchesT_alt]
  constructor
  · rintro ⟨e, hm, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · simp only [matchesT_seq_cons, matchesT_seq_nil] at h
      obtain ⟨a, b, rfl, ha, c, d, rfl, hc, rfl⟩ := h
      simpa using DocS.mk a c (types_iff.mp ha) (root_iff.mp hc)
    · simp only [matchesT_seq_cons, matchesT_seq_nil, commentOpt_iff] at h
      obtain ⟨a, b, rfl, ha, c, d, rfl, hc, e, f, rfl, he, rfl⟩ := h
      rcases he with rfl | rfl
      · simpa using DocS.endsWithType a c (types_iff.mp ha) (typedef_iff.mp hc)
      · simpa using DocS.endsWithTypeComment a c (types_iff.mp ha) (typedef_iff.mp hc)
  · intro h
    cases h with
    | mk t1 t2 h1 h2 =>
      refine ⟨.seq [.ref "type_section", .ref "root_section"], by simp, ?_⟩
      simp only [matchesT_seq_cons, matchesT_seq_nil]
      exact ⟨t1, t2, rfl, types_iff.mpr h1, t2, [], by simp, root_iff.mpr h2, rfl⟩
    | endsWithType t1 d h1 h2 =>
      refine ⟨.seq [.ref "type_section", .ref "type_def", .opt (.ref "comment")], by simp, ?_⟩
      simp only [matchesT_seq_cons, matchesT_seq_nil, commentOpt_iff]
      exact ⟨t1, d, rfl, types_iff.mpr h1, d, [], by simp, typedef_iff.mpr h2, [], [], by simp, .inl rfl, rfl⟩
    | endsWithTypeComment t1 d h1 h2 =>
      refine ⟨.seq [.ref "type_section", .ref "type_def", .opt (.ref "comment")], by simp, ?_⟩
      simp only [matchesT_seq_cons, matchesT_seq_nil, commentOpt_iff]
      exact ⟨t1, d ++ [.comment], by simp, types_iff.mpr h1, d, [.comment], rfl, typedef_iff.mpr h2,
        [.comment], [], by simp, .inr rfl, rfl⟩


/-! ### 仕様（`DocP`）は、構文の形の導出に落とせる -/

mutual
  theorem TypeP.toS : ∀ {pre : List Tok} {c x : Ty}, TypeP pre c x → TypeS pre
    | _, _, _, .scalar ts t hs => .scalar ts t hs
    | _, _, _, .ref n => .ref n
    | _, _, _, .arrScalar ts t hs => .arrScalar ts t hs
    | _, _, _, .arrRef n => .arrRef n
    | _, _, _, .arrBlock ts _es c x hb _ => .arrBlock ts hb.toS

  theorem FieldP.toS : ∀ {f : List Tok} {e : Entry}, FieldP f e → FieldS f
    | _, _, .typ m n ts c x hm hT => .typ m n ts hm hT.toS
    | _, _, .change n t1 t2 c _c' x _x' h1 h2 => .change n t1 t2 h1.toS h2.toS
    | _, _, .block m n ts _es c x hm hB _ => .block m n ts hm hB.toS

  theorem BlockP.toS : ∀ {pre : List Tok} {es : List Entry}, BlockP pre es → BlockS pre
    | _, _, .empty => .empty
    | _, _, .body le ts es hle hL => .body le ts hle hL.toS

  theorem LinesP.toS : ∀ {pre : List Tok} {es : List Entry}, LinesP pre es → LinesS pre
    | _, _, .nil => .nil
    | _, _, .blank le rest es hle hL => .blank le rest hle hL.toS
    | _, _, .field f le rest e es hF hle hL => .field f le rest hF.toS hle hL.toS
end

theorem TypeDefP.toS {d : List Tok} {t : String × TypeDoc} (h : TypeDefP d t) : TypeDefS d := by
  cases h with
  | mk m n bs es c x hm hb _ => exact .mk m n bs hm hb.toS

theorem TypesP.toS {t1 : List Tok} {types : List (String × TypeDoc)} (h : TypesP t1 types) : TypesS t1 := by
  induction h with
  | nil => exact .nil
  | blank le rest ts hle _ ih => exact .blank le rest hle ih
  | «def» d le rest t ts hD hle _ ih => exact .def d le rest hD.toS hle ih

theorem RootP.toS {t : List Tok} {es : List Entry} (h : RootP t es) : RootS t := by
  cases h with
  | lines _ es hL => exact .lines _ hL.toS
  | last a f es e hL hF => exact .last a f hL.toS hF.toS
  | lastComment a f es e hL hF => exact .lastComment a f hL.toS hF.toS
  | onlyComment a es hL => exact .onlyComment a hL.toS

theorem DocP.toS {ts : List Tok} {d : Doc} (h : DocP ts d) : DocS ts := by
  cases h with
  | mk t1 t2 types es hT hR _ _ _ => exact .mk t1 t2 hT.toS hR.toS
  | endsWithType t1 dd types t hT hD _ _ => exact .endsWithType t1 dd hT.toS hD.toS
  | endsWithTypeComment t1 dd types t hT hD _ _ => exact .endsWithTypeComment t1 dd hT.toS hD.toS

/-- 文法の値（`Spec/ContractBnf.lean`）が表す言語は、構文の形（`DocS`）の言語である。 -/
theorem contract_grammar_iff (ts : List Tok) : MatchesT (.ref "contract_file") ts ↔ DocS ts := file_iff

/-- 仕様（`DocP`）の文は、すべて、文法に合う。文法は、重複した名前と、未定義の型の参照を許す点だけが、仕様と違う。 -/
theorem docP_in_grammar {ts : List Tok} {d : Doc} (h : DocP ts d) : MatchesT (.ref "contract_file") ts :=
  (contract_grammar_iff ts).mpr h.toS

end Natsuzora.Contract
