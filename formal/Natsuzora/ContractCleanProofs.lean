import Natsuzora.Spec.ContractRelaxed
import Natsuzora.Spec.ContractSyntax
import Natsuzora.ContractBnfProofs

/-! 仕様（`DocP`）は、構文の形（`DocS`）に、重複と未定義の型の制約を加えたものである。

- `docP_iff_clean`：`DocP ts d` は、ちょうど、条件 `cl` が成り立つ `DocR ts d cl` である。
- `docS_relaxed`：構文の形に合う文は、どれも、条件つきの導出 `DocR ts d cl` を持つ。
  条件が成り立てば、`DocP ts d` である（`docR_toP`）。

したがって、文法の言語（`contract_grammar_iff`）と仕様の言語の差は、`cl` が表す制約だけである。 -/

namespace Natsuzora.Contract

open _root_.Natsuzora.Contract.Bnf

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ### 畳み込み -/

theorem fold_toR : ∀ {es : List Entry} {c x : Props}, Fold es c x → FoldR es c x
  | _, _, _, .nil => .nil
  | _, _, _, .cons m n a b es c x h _ => .cons m n a b es c x (fold_toR h)

theorem fold_nodup : ∀ {es : List Entry} {c x : Props}, Fold es c x → NamesNodup es
  | _, _, _, .nil => by simp [NamesNodup]
  | _, _, _, .cons m n a b es c x h hn => by
    have := fold_nodup h
    unfold NamesNodup at this ⊢
    simp only [List.map_cons, List.nodup_cons]
    exact ⟨hn, this⟩

theorem foldR_toFold : ∀ {es : List Entry} {c x : Props}, FoldR es c x → NamesNodup es → Fold es c x
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons m n a b es c x h, hn => by
    unfold NamesNodup at hn
    simp only [List.map_cons, List.nodup_cons] at hn
    exact .cons m n a b es c x (foldR_toFold h hn.2) hn.1

theorem foldR_exists : ∀ es : List Entry, ∃ c x, FoldR es c x
  | [] => ⟨.nil, .nil, .nil⟩
  | (m, n, a, b) :: es => by
    obtain ⟨c, x, h⟩ := foldR_exists es
    exact ⟨_, _, .cons m n a b es c x h⟩

/-! ### 仕様 → 条件つき -/

mutual
  theorem typeP_toR : ∀ {pre : List Tok} {c x : Ty}, TypeP pre c x → ∃ cl, TypeR pre c x cl ∧ cl
    | _, _, _, .scalar ts t hs => ⟨True, .scalar ts t hs, trivial⟩
    | _, _, _, .ref n => ⟨True, .ref n, trivial⟩
    | _, _, _, .arrScalar ts t hs => ⟨True, .arrScalar ts t hs, trivial⟩
    | _, _, _, .arrRef n => ⟨True, .arrRef n, trivial⟩
    | _, _, _, .arrBlock ts es c x hb hf => by
      obtain ⟨cb, hb', hcb⟩ := blockP_toR hb
      exact ⟨_, .arrBlock ts es c x cb hb' (fold_toR hf), hcb, fold_nodup hf⟩

  theorem fieldP_toR : ∀ {f : List Tok} {e : Entry}, FieldP f e → ∃ cl, FieldR f e cl ∧ cl
    | _, _, .typ m n ts c x hm hT => by
      obtain ⟨cl, h, hc⟩ := typeP_toR hT
      exact ⟨cl, .typ m n ts c x cl hm h, hc⟩
    | _, _, .change n t1 t2 c c' x x' h1 h2 => by
      obtain ⟨cl1, h1', hc1⟩ := typeP_toR h1
      obtain ⟨cl2, h2', hc2⟩ := typeP_toR h2
      exact ⟨_, .change n t1 t2 c c' x x' cl1 cl2 h1' h2', hc1, hc2⟩
    | _, _, .block m n ts es c x hm hB hf => by
      obtain ⟨cb, hb', hcb⟩ := blockP_toR hB
      exact ⟨_, .block m n ts es c x cb hm hb' (fold_toR hf), hcb, fold_nodup hf⟩

  theorem blockP_toR : ∀ {pre : List Tok} {es : List Entry}, BlockP pre es → ∃ cl, BlockR pre es cl ∧ cl
    | _, _, .empty => ⟨True, .empty, trivial⟩
    | _, _, .body le ts es hle hL => by
      obtain ⟨cl, h, hc⟩ := linesP_toR hL
      exact ⟨cl, .body le ts es cl hle h, hc⟩

  theorem linesP_toR : ∀ {pre : List Tok} {es : List Entry}, LinesP pre es → ∃ cl, LinesR pre es cl ∧ cl
    | _, _, .nil => ⟨True, .nil, trivial⟩
    | _, _, .blank le rest es hle hL => by
      obtain ⟨cl, h, hc⟩ := linesP_toR hL
      exact ⟨cl, .blank le rest es cl hle h, hc⟩
    | _, _, .field f le rest e es hF hle hL => by
      obtain ⟨cf, hf, hcf⟩ := fieldP_toR hF
      obtain ⟨cl, h, hc⟩ := linesP_toR hL
      exact ⟨_, .field f le rest e es cf cl hf hle h, hcf, hc⟩
end

/-! ### 条件つき → 仕様 -/

mutual
  theorem typeR_toP : ∀ {pre : List Tok} {c x : Ty} {cl : Prop}, TypeR pre c x cl → cl → TypeP pre c x
    | _, _, _, _, .scalar ts t hs, _ => .scalar ts t hs
    | _, _, _, _, .ref n, _ => .ref n
    | _, _, _, _, .arrScalar ts t hs, _ => .arrScalar ts t hs
    | _, _, _, _, .arrRef n, _ => .arrRef n
    | _, _, _, _, .arrBlock ts es c x cb hb hf, h =>
      .arrBlock ts es c x (blockR_toP hb h.1) (foldR_toFold hf h.2)

  theorem fieldR_toP : ∀ {f : List Tok} {e : Entry} {cl : Prop}, FieldR f e cl → cl → FieldP f e
    | _, _, _, .typ m n ts c x cl hm hT, h => .typ m n ts c x hm (typeR_toP hT h)
    | _, _, _, .change n t1 t2 c c' x x' cl1 cl2 h1 h2, h =>
      .change n t1 t2 c c' x x' (typeR_toP h1 h.1) (typeR_toP h2 h.2)
    | _, _, _, .block m n ts es c x cb hm hB hf, h =>
      .block m n ts es c x hm (blockR_toP hB h.1) (foldR_toFold hf h.2)

  theorem blockR_toP : ∀ {pre : List Tok} {es : List Entry} {cl : Prop}, BlockR pre es cl → cl → BlockP pre es
    | _, _, _, .empty, _ => .empty
    | _, _, _, .body le ts es cl hle hL, h => .body le ts es hle (linesR_toP hL h)

  theorem linesR_toP : ∀ {pre : List Tok} {es : List Entry} {cl : Prop}, LinesR pre es cl → cl → LinesP pre es
    | _, _, _, .nil, _ => .nil
    | _, _, _, .blank le rest es cl hle hL, h => .blank le rest es hle (linesR_toP hL h)
    | _, _, _, .field f le rest e es cf cl hf hle hL, h =>
      .field f le rest e es (fieldR_toP hf h.1) hle (linesR_toP hL h.2)
end

/-! ### 構文の形 → 条件つき -/

mutual
  theorem typeS_toR : ∀ {pre : List Tok}, TypeS pre → ∃ c x cl, TypeR pre c x cl
    | _, .scalar ts t hs => ⟨t, t, _, .scalar ts t hs⟩
    | _, .ref n => ⟨_, _, _, .ref n⟩
    | _, .arrScalar ts t hs => ⟨_, _, _, .arrScalar ts t hs⟩
    | _, .arrRef n => ⟨_, _, _, .arrRef n⟩
    | _, .arrBlock ts hb => by
      obtain ⟨es, cb, h⟩ := blockS_toR hb
      obtain ⟨c, x, hf⟩ := foldR_exists es
      exact ⟨_, _, _, .arrBlock ts es c x cb h hf⟩

  theorem fieldS_toR : ∀ {f : List Tok}, FieldS f → ∃ e cl, FieldR f e cl
    | _, .typ m n ts hm hT => by
      obtain ⟨c, x, cl, h⟩ := typeS_toR hT
      exact ⟨_, _, .typ m n ts c x cl hm h⟩
    | _, .change n t1 t2 h1 h2 => by
      obtain ⟨c, c', cl1, h1'⟩ := typeS_toR h1
      obtain ⟨x', x, cl2, h2'⟩ := typeS_toR h2
      exact ⟨_, _, .change n t1 t2 c c' x x' cl1 cl2 h1' h2'⟩
    | _, .block m n ts hm hB => by
      obtain ⟨es, cb, h⟩ := blockS_toR hB
      obtain ⟨c, x, hf⟩ := foldR_exists es
      exact ⟨_, _, .block m n ts es c x cb hm h hf⟩

  theorem blockS_toR : ∀ {ts : List Tok}, BlockS ts → ∃ es cl, BlockR ts es cl
    | _, .empty => ⟨_, _, .empty⟩
    | _, .body le ts hle hL => by
      obtain ⟨es, cl, h⟩ := linesS_toR hL
      exact ⟨es, cl, .body le ts es cl hle h⟩

  theorem linesS_toR : ∀ {ts : List Tok}, LinesS ts → ∃ es cl, LinesR ts es cl
    | _, .nil => ⟨_, _, .nil⟩
    | _, .blank le rest hle hL => by
      obtain ⟨es, cl, h⟩ := linesS_toR hL
      exact ⟨es, cl, .blank le rest es cl hle h⟩
    | _, .field f le rest hF hle hL => by
      obtain ⟨e, cf, hf⟩ := fieldS_toR hF
      obtain ⟨es, cl, h⟩ := linesS_toR hL
      exact ⟨e :: es, _, .field f le rest e es cf cl hf hle h⟩
end

/-! ### ファイル全体 -/

theorem typeDefP_toR {d : List Tok} {t : String × TypeDoc} (h : TypeDefP d t) : ∃ cl, TypeDefR d t cl ∧ cl := by
  cases h with
  | mk m n bs es c x hm hb hf =>
    obtain ⟨cb, hb', hcb⟩ := blockP_toR hb
    exact ⟨_, .mk m n bs es c x cb hm hb' (fold_toR hf), hcb, fold_nodup hf⟩

theorem typeDefR_toP {d : List Tok} {t : String × TypeDoc} {cl : Prop} (h : TypeDefR d t cl) (hc : cl) :
    TypeDefP d t := by
  cases h with
  | mk m n bs es c x cb hm hb hf => exact .mk m n bs es c x hm (blockR_toP hb hc.1) (foldR_toFold hf hc.2)

theorem typeDefS_toR {d : List Tok} (h : TypeDefS d) : ∃ t cl, TypeDefR d t cl := by
  cases h with
  | mk m n bs hm hb =>
    obtain ⟨es, cb, h⟩ := blockS_toR hb
    obtain ⟨c, x, hf⟩ := foldR_exists es
    exact ⟨_, _, .mk m n bs es c x cb hm h hf⟩

theorem typesP_toR {t1 : List Tok} {types : List (String × TypeDoc)} (h : TypesP t1 types) :
    ∃ cl, TypesR t1 types cl ∧ cl := by
  induction h with
  | nil => exact ⟨True, .nil, trivial⟩
  | blank le rest ts hle _ ih =>
    obtain ⟨cl, h, hc⟩ := ih
    exact ⟨cl, .blank le rest ts cl hle h, hc⟩
  | «def» d le rest t ts hD hle _ ih =>
    obtain ⟨cd, hd, hcd⟩ := typeDefP_toR hD
    obtain ⟨cl, h, hc⟩ := ih
    exact ⟨_, .def d le rest t ts cd cl hd hle h, hcd, hc⟩

theorem typesR_toP {t1 : List Tok} {types : List (String × TypeDoc)} {cl : Prop} (h : TypesR t1 types cl) (hc : cl) :
    TypesP t1 types := by
  induction h with
  | nil => exact .nil
  | blank le rest ts cl hle _ ih => exact .blank le rest ts hle (ih hc)
  | «def» d le rest t ts cd cl hd hle _ ih => exact .def d le rest t ts (typeDefR_toP hd hc.1) hle (ih hc.2)

theorem typesS_toR {t1 : List Tok} (h : TypesS t1) : ∃ types cl, TypesR t1 types cl := by
  induction h with
  | nil => exact ⟨_, _, .nil⟩
  | blank le rest hle _ ih =>
    obtain ⟨ts, cl, h⟩ := ih
    exact ⟨ts, cl, .blank le rest ts cl hle h⟩
  | «def» d le rest hD hle _ ih =>
    obtain ⟨t, cd, hd⟩ := typeDefS_toR hD
    obtain ⟨ts, cl, h⟩ := ih
    exact ⟨t :: ts, _, .def d le rest t ts cd cl hd hle h⟩

theorem rootP_toR {t : List Tok} {es : List Entry} (h : RootP t es) : ∃ cl, RootR t es cl ∧ cl := by
  cases h with
  | lines ts es hL =>
    obtain ⟨cl, h, hc⟩ := linesP_toR hL
    exact ⟨cl, .lines _ es cl h, hc⟩
  | last a f es e hL hF =>
    obtain ⟨cl, h, hc⟩ := linesP_toR hL
    obtain ⟨cf, hf, hcf⟩ := fieldP_toR hF
    exact ⟨_, .last a f es e cl cf h hf, hc, hcf⟩
  | lastComment a f es e hL hF =>
    obtain ⟨cl, h, hc⟩ := linesP_toR hL
    obtain ⟨cf, hf, hcf⟩ := fieldP_toR hF
    exact ⟨_, .lastComment a f es e cl cf h hf, hc, hcf⟩
  | onlyComment a es hL =>
    obtain ⟨cl, h, hc⟩ := linesP_toR hL
    exact ⟨cl, .onlyComment a es cl h, hc⟩

theorem rootR_toP {t : List Tok} {es : List Entry} {cl : Prop} (h : RootR t es cl) (hc : cl) : RootP t es := by
  cases h with
  | lines ts es cl h => exact .lines _ es (linesR_toP h hc)
  | last a f es e cl cf h hf => exact .last a f es e (linesR_toP h hc.1) (fieldR_toP hf hc.2)
  | lastComment a f es e cl cf h hf => exact .lastComment a f es e (linesR_toP h hc.1) (fieldR_toP hf hc.2)
  | onlyComment a es cl h => exact .onlyComment a es (linesR_toP h hc)

theorem rootS_toR {t : List Tok} (h : RootS t) : ∃ es cl, RootR t es cl := by
  cases h with
  | lines ts hL =>
    obtain ⟨es, cl, h⟩ := linesS_toR hL
    exact ⟨es, cl, .lines _ es cl h⟩
  | last a f hL hF =>
    obtain ⟨es, cl, h⟩ := linesS_toR hL
    obtain ⟨e, cf, hf⟩ := fieldS_toR hF
    exact ⟨_, _, .last a f es e cl cf h hf⟩
  | lastComment a f hL hF =>
    obtain ⟨es, cl, h⟩ := linesS_toR hL
    obtain ⟨e, cf, hf⟩ := fieldS_toR hF
    exact ⟨_, _, .lastComment a f es e cl cf h hf⟩
  | onlyComment a hL =>
    obtain ⟨es, cl, h⟩ := linesS_toR hL
    exact ⟨es, cl, .onlyComment a es cl h⟩

/-- 仕様（`DocP`）の文は、条件が成り立つ `DocR` の導出を持つ。 -/
theorem docP_toR {ts : List Tok} {d : Doc} (h : DocP ts d) : ∃ cl, DocR ts d cl ∧ cl := by
  cases h with
  | mk t1 t2 types es hT hR hn1 hn2 hr =>
    obtain ⟨c1, h1, hc1⟩ := typesP_toR hT
    obtain ⟨c2, h2, hc2⟩ := rootP_toR hR
    exact ⟨_, .mk t1 t2 types es c1 c2 h1 h2, hc1, hc2, hn1, hn2, hr⟩
  | endsWithType t1 dd types t hT hD hn hr =>
    obtain ⟨c1, h1, hc1⟩ := typesP_toR hT
    obtain ⟨cd, h2, hcd⟩ := typeDefP_toR hD
    exact ⟨_, .endsWithType t1 dd types t c1 cd h1 h2, hc1, hcd, hn, hr⟩
  | endsWithTypeComment t1 dd types t hT hD hn hr =>
    obtain ⟨c1, h1, hc1⟩ := typesP_toR hT
    obtain ⟨cd, h2, hcd⟩ := typeDefP_toR hD
    exact ⟨_, .endsWithTypeComment t1 dd types t c1 cd h1 h2, hc1, hcd, hn, hr⟩

/-- 条件が成り立つ `DocR` の導出は、仕様（`DocP`）の文である。 -/
theorem docR_toP {ts : List Tok} {d : Doc} {cl : Prop} (h : DocR ts d cl) (hc : cl) : DocP ts d := by
  cases h with
  | mk t1 t2 types es c1 c2 h1 h2 =>
    exact .mk t1 t2 types es (typesR_toP h1 hc.1) (rootR_toP h2 hc.2.1) hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
  | endsWithType t1 dd types t c1 cd h1 h2 =>
    exact .endsWithType t1 dd types t (typesR_toP h1 hc.1) (typeDefR_toP h2 hc.2.1) hc.2.2.1 hc.2.2.2
  | endsWithTypeComment t1 dd types t c1 cd h1 h2 =>
    exact .endsWithTypeComment t1 dd types t (typesR_toP h1 hc.1) (typeDefR_toP h2 hc.2.1) hc.2.2.1 hc.2.2.2

/-- 構文の形に合う文は、どれも、`DocR` の導出を持つ。 -/
theorem docS_toR {ts : List Tok} (h : DocS ts) : ∃ d cl, DocR ts d cl := by
  cases h with
  | mk t1 t2 h1 h2 =>
    obtain ⟨types, c1, a⟩ := typesS_toR h1
    obtain ⟨es, c2, b⟩ := rootS_toR h2
    exact ⟨_, _, .mk t1 t2 types es c1 c2 a b⟩
  | endsWithType t1 d h1 h2 =>
    obtain ⟨types, c1, a⟩ := typesS_toR h1
    obtain ⟨t, cd, b⟩ := typeDefS_toR h2
    exact ⟨_, _, .endsWithType t1 d types t c1 cd a b⟩
  | endsWithTypeComment t1 d h1 h2 =>
    obtain ⟨types, c1, a⟩ := typesS_toR h1
    obtain ⟨t, cd, b⟩ := typeDefS_toR h2
    exact ⟨_, _, .endsWithTypeComment t1 d types t c1 cd a b⟩

/-- 仕様（`DocP`）は、ちょうど、条件が成り立つ `DocR` である。 -/
theorem docP_iff_clean (ts : List Tok) (d : Doc) : DocP ts d ↔ ∃ cl, DocR ts d cl ∧ cl :=
  ⟨docP_toR, fun ⟨_, h, hc⟩ => docR_toP h hc⟩

/-- 逆向き：文法に合う文は、条件つきの導出を持つ。条件（重複がなく、型参照が定義済み）が成り立てば、仕様の文である。 -/
theorem docS_relaxed {ts : List Tok} (h : DocS ts) : ∃ d cl, DocR ts d cl ∧ (cl → DocP ts d) := by
  obtain ⟨d, cl, hr⟩ := docS_toR h
  exact ⟨d, cl, hr, docR_toP hr⟩

/-- 文法の値に合う文は、条件つきの導出を持つ。条件（重複がなく、型参照が定義済み）が成り立てば、仕様の文である。
文法と仕様の差は、この条件だけである（逆向きは `docP_in_grammar`）。 -/
theorem grammar_converse {ts : List Tok} (h : MatchesT (.ref "contract_file") ts) :
    ∃ d cl, DocR ts d cl ∧ (cl → DocP ts d) :=
  docS_relaxed ((contract_grammar_iff ts).mp h)

end Natsuzora.Contract
