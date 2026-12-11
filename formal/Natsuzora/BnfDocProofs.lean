import Natsuzora.BnfLang
import Natsuzora.TrimSpec
import Natsuzora.Spec.Eval
import Natsuzora.LexProofs
import Natsuzora.TrimProofs

/-! 文法の値（`Spec/Bnf.lean`）が、字句規則と文法に合う入力を、すべて受理すること（`bnf_of_loads`）。

`BnfLang.lean` が、タグ 1 つ 1 つの規則を示した。ここでは、`NODES`（テキストとタグの並び）と、ブロックの入れ子を扱う。 -/

namespace Natsuzora

/-! ### `{[` を含まない文字列（`TEXT`） -/

/-- `{[` を含まない。 -/
def NC (s : List Char) : Prop := ∀ p q : List Char, s ≠ p ++ ['{', '['] ++ q

theorem rule_TEXT (s : List Char) : Matches (.ref "TEXT") s ↔ NC s := by
  rw [matches_rule (n := "TEXT") rfl]
  exact matches_not

theorem nc_nil : NC [] := by
  intro p q h
  have := congrArg List.length h
  simp at this

theorem nc_single (c : Char) : NC [c] := by
  intro p q h
  have := congrArg List.length h
  simp at this
  omega

theorem nc_cons (c : Char) (t : List Char) (ht : NC t) (hc : c ≠ '{' ∨ t.head? ≠ some '[') :
    NC (c :: t) := by
  intro p q h
  cases p with
  | nil =>
    simp at h
    obtain ⟨rfl, h2⟩ := h
    cases t with
    | nil => simp at h2
    | cons x t' => simp at h2; rcases hc with hc | hc <;> simp_all
  | cons x p' =>
    simp at h
    obtain ⟨_, h2⟩ := h
    exact ht p' q (by simpa using h2)

theorem nc_append (a b : List Char) (ha : NC a) (hb : NC b) (hh : b.head? ≠ some '[') : NC (a ++ b) := by
  intro p q h
  have h' : p ++ (['{', '['] ++ q) = a ++ b := by simpa [List.append_assoc] using h.symm
  rcases List.append_eq_append_iff.mp h' with ⟨a', ha', hb'⟩ | ⟨c', hc', hd'⟩
  · -- a = p ++ a', b ++ ... : ['{','['] ++ q = a' ++ b
    cases a' with
    | nil => simp at hb'; exact hb [] q (by simpa using hb'.symm)
    | cons x a'' =>
      cases a'' with
      | nil =>
        simp at hb'
        obtain ⟨rfl, hb''⟩ := hb'
        exact hh (by rw [← hb'']; simp)
      | cons y a3 =>
        simp at hb'
        obtain ⟨rfl, rfl, _⟩ := hb'
        exact ha p a3 (by simpa using ha')
  · exact hb c' q (by simpa [List.append_assoc] using hd')

/-! ### `NODES` の形 -/

theorem rule_TEXT_opt (t : List Char) : Matches (.opt (.ref "TEXT")) t ↔ NC t := by
  rw [matches_opt, rule_TEXT]
  constructor
  · rintro (rfl | h)
    · exact nc_nil
    · exact h
  · intro h; exact Or.inr h

theorem node_piece (y : List Char) :
    Matches (.seq [.ref "TAG_NODE", .opt (.ref "TEXT")]) y ↔
      ∃ n t, y = n ++ t ∧ Matches (.ref "TAG_NODE") n ∧ NC t := by
  rw [matches_seq]; simp only [SeqM]
  constructor
  · rintro ⟨a, b, rfl, ha, c, d, rfl, hc, rfl⟩
    exact ⟨a, c, by simp, ha, (rule_TEXT_opt _).mp hc⟩
  · rintro ⟨n, t, rfl, hn, ht⟩
    exact ⟨n, t, rfl, hn, t, [], by simp, (rule_TEXT_opt _).mpr ht, rfl⟩

theorem pieces_pairs : ∀ ws : List (List Char),
    (∀ y ∈ ws, ∃ n t, y = n ++ t ∧ Matches (.ref "TAG_NODE") n ∧ NC t) →
    ∃ ps : List (List Char × List Char), ws = ps.map (fun p => p.1 ++ p.2) ∧
      ∀ p ∈ ps, Matches (.ref "TAG_NODE") p.1 ∧ NC p.2
  | [], _ => ⟨[], rfl, by simp⟩
  | y :: ys, hall => by
    obtain ⟨n, t, rfl, hn, ht⟩ := hall y (by simp)
    obtain ⟨ps, rfl, hps⟩ := pieces_pairs ys (fun z hz => hall z (by simp [hz]))
    refine ⟨(n, t) :: ps, by simp, ?_⟩
    intro p hp
    simp at hp
    rcases hp with rfl | hp
    · exact ⟨hn, ht⟩
    · exact hps p hp

theorem rule_NODES_form (w : List Char) :
    Matches (.ref "NODES") w ↔
      ∃ (t0 : List Char) (ps : List (List Char × List Char)),
        w = t0 ++ (ps.map fun p => p.1 ++ p.2).flatten ∧ NC t0 ∧
        ∀ p ∈ ps, Matches (.ref "TAG_NODE") p.1 ∧ NC p.2 := by
  rw [matches_rule (n := "NODES") rfl]
  unfold_rule
  rw [matches_seq]; simp only [SeqM]
  constructor
  · rintro ⟨a, b, rfl, ha, c, d, rfl, hc, rfl⟩
    obtain ⟨ws, rfl, hall⟩ := matches_star.mp hc
    obtain ⟨ps, rfl, hps⟩ := pieces_pairs ws (fun y hy => (node_piece y).mp (hall y hy))
    exact ⟨a, ps, by simp, (rule_TEXT_opt _).mp ha, hps⟩
  · rintro ⟨t0, ps, rfl, ht, hps⟩
    refine ⟨t0, (ps.map fun p => p.1 ++ p.2).flatten, rfl, (rule_TEXT_opt _).mpr ht,
      (ps.map fun p => p.1 ++ p.2).flatten, [], by simp, ?_, rfl⟩
    refine matches_star.mpr ⟨ps.map (fun p => p.1 ++ p.2), rfl, ?_⟩
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    exact (node_piece _).mpr ⟨p.1, p.2, rfl, (hps p hp).1, (hps p hp).2⟩

/-! ### 先頭に足す -/

theorem nodes_nil : Matches (.ref "NODES") [] :=
  (rule_NODES_form _).mpr ⟨[], [], by simp, nc_nil, by simp⟩

/-- タグ 1 つ（`TAG_NODE`）を、`NODES` の先頭に足す。 -/
theorem prepend_node {n w : List Char} (hn : Matches (.ref "TAG_NODE") n)
    (hw : Matches (.ref "NODES") w) : Matches (.ref "NODES") (n ++ w) := by
  obtain ⟨t0, ps, rfl, ht, hps⟩ := (rule_NODES_form _).mp hw
  refine (rule_NODES_form _).mpr ⟨[], (n, t0) :: ps, by simp, nc_nil, ?_⟩
  intro p hp
  simp at hp
  rcases hp with rfl | hp
  · exact ⟨hn, ht⟩
  · exact hps p hp

/-- 1 文字を、`NODES` の先頭に足す（`{` のあとに `[` が続かない限り）。 -/
theorem prepend_char {c : Char} {w : List Char} (hw : Matches (.ref "NODES") w)
    (hc : c ≠ '{' ∨ w.head? ≠ some '[') : Matches (.ref "NODES") (c :: w) := by
  obtain ⟨t0, ps, rfl, ht, hps⟩ := (rule_NODES_form _).mp hw
  by_cases h0 : t0 = []
  · subst h0
    refine (rule_NODES_form _).mpr ⟨[c], ps, by simp, nc_single c, hps⟩
  · refine (rule_NODES_form _).mpr ⟨c :: t0, ps, by simp, nc_cons c t0 ht ?_, hps⟩
    rcases hc with hc | hc
    · exact Or.inl hc
    · right
      cases t0 with
      | nil => exact absurd rfl h0
      | cons x t' => simpa using hc

/-! ### `TAG_NODE` -/

theorem tagNode_of {X : String} {n : List Char}
    (hX : Ex.ref X ∈ [Ex.ref "VAR_NODE", Ex.ref "IF_BLOCK", Ex.ref "UNLESS_BLOCK", Ex.ref "EACH_BLOCK",
      Ex.ref "UNSECURE_OUTPUT", Ex.ref "INCLUDE_NODE", Ex.ref "COMMENT", Ex.ref "DELIMITER_ESCAPE"])
    (h : Matches (.ref X) n) : Matches (.ref "TAG_NODE") n := by
  rw [matches_rule (n := "TAG_NODE") rfl]
  unfold_rule
  rw [matches_alt]
  exact ⟨.ref X, hX, h⟩

/-! ### エスケープを含むテキスト -/

theorem encText_head_ne : ∀ (r w : List Char), r.head? ≠ some '[' → w.head? ≠ some '[' →
    (encText r ++ w).head? ≠ some '[' := by
  intro r w hr hw
  cases r with
  | nil => simpa [encText] using hw
  | cons x r2 =>
    by_cases h : x = '{' ∧ r2.head? = some '['
    · obtain ⟨rfl, h2⟩ := h
      cases r2 with
      | nil => simp at h2
      | cons y r3 =>
        simp at h2; subst h2
        simp [encText]
    · rw [encText_cons_ne x r2 h]
      simpa using hr

/-- テキスト（`{[` を含んでよい）を、`encText` で書き直したものを、`NODES` の先頭に足す。 -/
theorem nodes_encText : ∀ (s w : List Char), Matches (.ref "NODES") w → w.head? ≠ some '[' →
    Matches (.ref "NODES") (encText s ++ w)
  | [], w, hw, _ => by simpa [encText] using hw
  | c :: r, w, hw, hh => by
    by_cases hesc : c = '{' ∧ ∃ r', r = '[' :: r'
    · obtain ⟨rfl, r', rfl⟩ := hesc
      have ih := nodes_encText r' w hw hh
      have e : encText ('{' :: '[' :: r') ++ w = ['{', '[', '{', ']', '}'] ++ (encText r' ++ w) := by
        simp [encText]
      rw [e]
      exact prepend_node (tagNode_of (by simp)
        ((node_DELIMITER_ESCAPE _).mpr rfl)) ih
    · have hc : ¬(c = '{' ∧ r.head? = some '[') := by
        rintro ⟨h1, h2⟩
        apply hesc
        refine ⟨h1, ?_⟩
        cases r with
        | nil => simp at h2
        | cons y r' => simp at h2; subst h2; exact ⟨r', rfl⟩
      have ih := nodes_encText r w hw hh
      rw [encText_cons_ne c r hc, List.cons_append]
      apply prepend_char ih
      by_cases hc' : c = '{'
      · right
        subst hc'
        have hr : r.head? ≠ some '[' := fun h => hc ⟨rfl, h⟩
        exact encText_head_ne r w hr hh
      · exact Or.inl hc'
termination_by s => s.length

/-! ### トークン列 -/

theorem tokTags_text (s : String) (ts : List Tok) : tokTags (.text s :: ts) = tokTags ts := by
  simp [tokTags]

theorem tokTags_comment {l r : Bool} {i : List Char} (ts : List Tok) (hc : i.head? = some '%') :
    tokTags (.tag l r i :: ts) = tokTags ts := by
  simp [tokTags, hc]

theorem tokTags_tag {l r : Bool} {i : List Char} (ts : List Tok) (hc : i.head? ≠ some '%') :
    tokTags (.tag l r i :: ts) = i :: tokTags ts := by
  simp [tokTags, hc]

theorem tokTags_append (a b : List Tok) : tokTags (a ++ b) = tokTags a ++ tokTags b := by
  simp [tokTags, List.filterMap_append]

theorem wf_tail {t : Tok} {r : List Tok} (h : WFToks (t :: r)) : WFToks r := by
  cases r with
  | nil => trivial
  | cons t2 r2 => exact h.2.2

theorem wf_head {t : Tok} {r : List Tok} (h : WFToks (t :: r)) : TokOk t := by
  cases r with
  | nil => exact h
  | cons t2 r2 => exact h.1

theorem wf_append_right : ∀ (a b : List Tok), WFToks (a ++ b) → WFToks b
  | [], b, h => h
  | t :: a, b, h => wf_append_right a b (wf_tail h)

theorem wf_append_left : ∀ (a b : List Tok), WFToks (a ++ b) → WFToks a
  | [], b, _ => trivial
  | [t], b, h => wf_head h
  | t1 :: t2 :: a, b, h => ⟨h.1, h.2.1, wf_append_left (t2 :: a) b h.2.2⟩

/-- テキストのあとに続くトークン列は、`[` で始まらない（続くのはタグ）。 -/
theorem unlex_after_text {s : String} {r : List Tok} (h : WFToks (Tok.text s :: r)) :
    (unlex r).head? ≠ some '[' := by
  cases r with
  | nil => simp [unlex]
  | cons t2 r2 =>
    cases t2 with
    | text s2 => exact absurd ⟨rfl, rfl⟩ h.2.1
    | tag l' r' m' => simp [unlex, unlexTok]

theorem unlexTok_tag_head (l r : Bool) (m : List Char) (w : List Char) :
    (unlexTok (.tag l r m) ++ w).head? = some '{' := by
  simp [unlexTok]

/-- コメントは、`TAG_NODE`。 -/
theorem comment_node {l r : Bool} {m : List Char} (htok : TokOk (.tag l r m))
    (hc : m.head? = some '%') : Matches (.ref "TAG_NODE") (unlexTok (.tag l r m)) := by
  cases m with
  | nil => simp at hc
  | cons x c =>
    simp at hc; subst hc
    refine tagNode_of (by simp) ((node_COMMENT _).mpr ⟨l, r, c, rfl, ?_⟩)
    intro p q hcq
    apply htok.1 ((if l then ['-'] else []) ++ '%' :: p) (q ++ (if r then ['-'] else []))
    simp [tagBody, hcq, List.append_assoc]

/-- コメントとテキストだけのトークン列（先頭に足す）。 -/
theorem nodes_pre : ∀ (pre : List Tok), WFToks pre → tokTags pre = [] →
    ∀ w : List Char, Matches (.ref "NODES") w → w.head? ≠ some '[' →
    Matches (.ref "NODES") (unlex pre ++ w)
  | [], _, _, w, hw, _ => by simpa [unlex] using hw
  | .text s :: pre', hwf, ht, w, hw, hh => by
    have ih := nodes_pre pre' (wf_tail hwf) (by simpa [tokTags_text] using ht) w hw hh
    have e : unlex (Tok.text s :: pre') ++ w = encText s.toList ++ (unlex pre' ++ w) := by
      simp [unlex, unlexTok]
    rw [e]
    apply nodes_encText _ _ ih
    cases pre' with
    | nil => simpa [unlex] using hh
    | cons t2 r2 =>
      cases t2 with
      | text s2 => exact absurd ⟨rfl, rfl⟩ hwf.2.1
      | tag l' r' m' => simp [unlex, unlexTok]
  | .tag l r m :: pre', hwf, ht, w, hw, hh => by
    have hcm : m.head? = some '%' := by
      by_cases hn : m.head? = some '%'
      · exact hn
      · rw [tokTags_tag _ hn] at ht
        simp at ht
    have ih := nodes_pre pre' (wf_tail hwf) (by simpa [tokTags_comment _ hcm] using ht) w hw hh
    have e : unlex (Tok.tag l r m :: pre') ++ w = unlexTok (.tag l r m) ++ (unlex pre' ++ w) := by
      simp [unlex]
    rw [e]
    exact prepend_node (comment_node (wf_head hwf) hcm) ih

/-! ### タグの並びとブロック -/

/-- タグの内側の文字列の列が、ブロックの対応を含めて、文法（テキストを除いたもの）に合う。
`P` は、タグの内側と `Tag` の関係（`TagGram`、または引数名の重複を許す形）。 -/
inductive NodesT (P : List Char → Tag → Prop) : List (List Char) → Prop where
  | nil : NodesT P []
  | var (inner : List Char) (p : Path) (mo : Modifier) (rest : List (List Char)) :
      P inner (.var p mo) → NodesT P rest → NodesT P (inner :: rest)
  | unsecure (inner : List Char) (p : Path) (rest : List (List Char)) :
      P inner (.unsecure p) → NodesT P rest → NodesT P (inner :: rest)
  | include (inner : List Char) (name : String) (args : List (String × Path))
      (rest : List (List Char)) :
      P inner (.include name args) → NodesT P rest → NodesT P (inner :: rest)
  | ifBlk (oi : List Char) (p : Path) (body : List (List Char)) (ci : List Char)
      (rest : List (List Char)) :
      P oi (.ifOpen p) → NodesT P body → P ci .ifClose → NodesT P rest →
      NodesT P (oi :: (body ++ ci :: rest))
  | ifElse (oi : List Char) (p : Path) (b1 : List (List Char)) (ei : List Char)
      (b2 : List (List Char)) (ci : List Char) (rest : List (List Char)) :
      P oi (.ifOpen p) → NodesT P b1 → P ei .elseTag → NodesT P b2 → P ci .ifClose →
      NodesT P rest → NodesT P (oi :: (b1 ++ ei :: (b2 ++ ci :: rest)))
  | unlessBlk (oi : List Char) (p : Path) (body : List (List Char)) (ci : List Char)
      (rest : List (List Char)) :
      P oi (.unlessOpen p) → NodesT P body → P ci .unlessClose → NodesT P rest →
      NodesT P (oi :: (body ++ ci :: rest))
  | eachBlk (oi : List Char) (p : Path) (name : String) (body : List (List Char)) (ci : List Char)
      (rest : List (List Char)) :
      P oi (.eachOpen p name) → NodesT P body → P ci .eachClose → NodesT P rest →
      NodesT P (oi :: (body ++ ci :: rest))

theorem tagsOf_append (a b : List Item) : tagsOf (a ++ b) = tagsOf a ++ tagsOf b := by
  simp [tagsOf, List.filterMap_append]

/-- 項目の列の文法（`Derives`）は、タグの並びの文法（`NodesT`）に合う。 -/
theorem nodesT_of_derives {items : List Item} {nodes : List Node} (h : Derives items nodes) :
    NodesT TagGram (tagsOf items) := by
  induction h with
  | nil => exact NodesT.nil
  | text s rest ns _ ih => simpa [tagsOf] using ih
  | var inner p m rest ns hv _ ih =>
    simpa [tagsOf] using NodesT.var inner p m _ hv (by simpa [tagsOf] using ih)
  | unsecure inner p rest ns hv _ ih =>
    simpa [tagsOf] using NodesT.unsecure inner p _ hv (by simpa [tagsOf] using ih)
  | «include» inner name args rest ns hv _ ih =>
    simpa [tagsOf] using NodesT.include inner name args _ hv (by simpa [tagsOf] using ih)
  | ifBlock oi ci p body rest nb ns ho _ hc _ ihb ihr =>
    simpa [tagsOf, tagsOf_append] using NodesT.ifBlk oi p _ ci _ ho ihb hc ihr
  | ifElse oi ei ci p b1 b2 rest n1 n2 ns ho _ he _ hc _ ih1 ih2 ihr =>
    simpa [tagsOf, tagsOf_append] using NodesT.ifElse oi p _ ei _ ci _ ho ih1 he ih2 hc ihr
  | unlessBlock oi ci p body rest nb ns ho _ hc _ ihb ihr =>
    simpa [tagsOf, tagsOf_append] using NodesT.unlessBlk oi p _ ci _ ho ihb hc ihr
  | eachBlock oi ci p name body rest nb ns ho _ hc _ ihb ihr =>
    simpa [tagsOf, tagsOf_append] using NodesT.eachBlk oi p name _ ci _ ho ihb hc ihr

theorem tokTags_split_two : ∀ (toks : List Tok) (a : List (List Char)) (x : List Char)
    (b : List (List Char)), tokTags toks = a ++ x :: b →
    ∃ (t1 : List Tok) (l r : Bool) (t2 : List Tok), toks = t1 ++ .tag l r x :: t2 ∧
      tokTags t1 = a ∧ tokTags t2 = b
  | [], a, x, b, h => by simp [tokTags] at h
  | .text s :: ts, a, x, b, h => by
    rw [tokTags_text] at h
    obtain ⟨t1, l, r, t2, rfl, h1, h2⟩ := tokTags_split_two ts a x b h
    exact ⟨.text s :: t1, l, r, t2, rfl, by rw [tokTags_text]; exact h1, h2⟩
  | .tag l r i :: ts, a, x, b, h => by
    by_cases hc : i.head? = some '%'
    · rw [tokTags_comment _ hc] at h
      obtain ⟨t1, l', r', t2, rfl, h1, h2⟩ := tokTags_split_two ts a x b h
      exact ⟨.tag l r i :: t1, l', r', t2, rfl, by rw [tokTags_comment _ hc]; exact h1, h2⟩
    · rw [tokTags_tag _ hc] at h
      cases a with
      | nil =>
        simp at h
        obtain ⟨rfl, h2⟩ := h
        exact ⟨[], l, r, ts, rfl, rfl, h2⟩
      | cons y a' =>
        simp at h
        obtain ⟨rfl, h2⟩ := h
        obtain ⟨t1, l', r', t2, rfl, h1, h3⟩ := tokTags_split_two ts a' x b h2
        exact ⟨.tag l r i :: t1, l', r', t2, rfl, by rw [tokTags_tag _ hc, h1], h3⟩

theorem case_gen {pre : List Tok} {nodeW wpost : List Char} (hwpre : WFToks pre)
    (hpre : tokTags pre = []) (hn : Matches (.ref "TAG_NODE") nodeW) (hh : nodeW.head? = some '{')
    (hp : Matches (.ref "NODES") wpost) :
    Matches (.ref "NODES") (unlex pre ++ (nodeW ++ wpost)) := by
  apply nodes_pre pre hwpre hpre _ (prepend_node hn hp)
  cases nodeW with
  | nil => simp at hh
  | cons c cs => simp at hh; subst hh; simp

theorem if_block_match {wo wb wc : List Char} (ho : Matches (.ref "IF_OPEN") wo)
    (hb : Matches (.ref "NODES") wb) (hc : Matches (.ref "IF_CLOSE") wc) :
    Matches (.ref "IF_BLOCK") (wo ++ (wb ++ wc)) := by
  rw [matches_rule (n := "IF_BLOCK") rfl]
  unfold_rule
  rw [matches_seq]; simp only [SeqM]
  exact ⟨wo, wb ++ ([] ++ (wc ++ [])), by simp, ho, wb, [] ++ (wc ++ []), rfl, hb, [], wc ++ [], rfl,
    matches_opt.mpr (Or.inl rfl), wc, [], by simp, hc, rfl⟩

theorem if_else_match {wo wb we wb2 wc : List Char} (ho : Matches (.ref "IF_OPEN") wo)
    (hb : Matches (.ref "NODES") wb) (he : Matches (.ref "ELSE_OPEN") we)
    (hb2 : Matches (.ref "NODES") wb2) (hc : Matches (.ref "IF_CLOSE") wc) :
    Matches (.ref "IF_BLOCK") (wo ++ (wb ++ ((we ++ wb2) ++ wc))) := by
  rw [matches_rule (n := "IF_BLOCK") rfl]
  unfold_rule
  rw [matches_seq]; simp only [SeqM]
  refine ⟨wo, wb ++ ((we ++ wb2) ++ (wc ++ [])), by simp, ho, wb, (we ++ wb2) ++ (wc ++ []), rfl, hb,
    we ++ wb2, wc ++ [], rfl, ?_, wc, [], by simp, hc, rfl⟩
  rw [matches_opt]
  right
  rw [matches_rule (n := "IF_ELSE_PART") rfl]
  unfold_rule
  rw [matches_seq]; simp only [SeqM]
  exact ⟨we, wb2, rfl, he, wb2, [], by simp, hb2, rfl⟩

theorem unless_block_match {wo wb wc : List Char} (ho : Matches (.ref "UNLESS_OPEN") wo)
    (hb : Matches (.ref "NODES") wb) (hc : Matches (.ref "UNLESS_CLOSE") wc) :
    Matches (.ref "UNLESS_BLOCK") (wo ++ (wb ++ wc)) := by
  rw [matches_rule (n := "UNLESS_BLOCK") rfl]
  unfold_rule
  rw [matches_seq]; simp only [SeqM]
  exact ⟨wo, wb ++ (wc ++ []), by simp, ho, wb, wc ++ [], rfl, hb, wc, [], by simp, hc, rfl⟩

theorem each_block_match {wo wb wc : List Char} (ho : Matches (.ref "EACH_OPEN") wo)
    (hb : Matches (.ref "NODES") wb) (hc : Matches (.ref "EACH_CLOSE") wc) :
    Matches (.ref "EACH_BLOCK") (wo ++ (wb ++ wc)) := by
  rw [matches_rule (n := "EACH_BLOCK") rfl]
  unfold_rule
  rw [matches_seq]; simp only [SeqM]
  exact ⟨wo, wb ++ (wc ++ []), by simp, ho, wb, wc ++ [], rfl, hb, wc, [], by simp, hc, rfl⟩

/-! ### 受理する -/

theorem nodes_of_nodesT {l : List (List Char)} (h : NodesT TagGram l) :
    ∀ toks : List Tok, WFToks toks → tokTags toks = l → Matches (.ref "NODES") (unlex toks) := by
  induction h with
  | nil =>
    intro toks hwf ht
    simpa using nodes_pre toks hwf ht [] nodes_nil (by simp)
  | var inner p mo rest hv _ ih =>
    intro toks hwf ht
    obtain ⟨pre, fl, fr, post, rfl, hpre, hpost⟩ := tokTags_split_two toks [] inner rest (by simpa using ht)
    have hwpre := wf_append_left _ _ hwf
    have hwpost : WFToks post := wf_tail (wf_append_right pre _ hwf)
    have e : unlex (pre ++ .tag fl fr inner :: post) =
        unlex pre ++ (unlexTok (.tag fl fr inner) ++ unlex post) := by simp [unlex_append, unlex]
    rw [e]
    exact case_gen hwpre hpre (tagNode_of (by simp) ((node_VAR _).mpr ⟨fl, fr, inner, p, mo, rfl, hv⟩))
      (by simp [unlexTok]) (ih post hwpost hpost)
  | unsecure inner p rest hv _ ih =>
    intro toks hwf ht
    obtain ⟨pre, fl, fr, post, rfl, hpre, hpost⟩ := tokTags_split_two toks [] inner rest (by simpa using ht)
    have hwpre := wf_append_left _ _ hwf
    have hwpost : WFToks post := wf_tail (wf_append_right pre _ hwf)
    have e : unlex (pre ++ .tag fl fr inner :: post) =
        unlex pre ++ (unlexTok (.tag fl fr inner) ++ unlex post) := by simp [unlex_append, unlex]
    rw [e]
    exact case_gen hwpre hpre (tagNode_of (by simp) ((node_UNSECURE _).mpr ⟨fl, fr, inner, p, rfl, hv⟩))
      (by simp [unlexTok]) (ih post hwpost hpost)
  | «include» inner name args rest hv _ ih =>
    intro toks hwf ht
    obtain ⟨pre, fl, fr, post, rfl, hpre, hpost⟩ := tokTags_split_two toks [] inner rest (by simpa using ht)
    have hwpre := wf_append_left _ _ hwf
    have hwpost : WFToks post := wf_tail (wf_append_right pre _ hwf)
    have e : unlex (pre ++ .tag fl fr inner :: post) =
        unlex pre ++ (unlexTok (.tag fl fr inner) ++ unlex post) := by simp [unlex_append, unlex]
    rw [e]
    exact case_gen hwpre hpre
      (tagNode_of (by simp) ((node_INCLUDE _).mpr ⟨fl, fr, inner, name, args, rfl,
        ((tagGram_include_iff _ _ _).mp hv).1⟩))
      (by simp [unlexTok]) (ih post hwpost hpost)
  | ifBlk oi p body ci rest ho _ hc _ ihb ihr =>
    intro toks hwf ht
    obtain ⟨pre, fl, fr, post1, rfl, hpre, hpost1⟩ :=
      tokTags_split_two toks [] oi (body ++ ci :: rest) (by simpa using ht)
    obtain ⟨mid, lc, rc, post, rfl, hmid, hpost⟩ := tokTags_split_two post1 body ci rest hpost1
    have hwpre := wf_append_left _ _ hwf
    have hw1 : WFToks (mid ++ .tag lc rc ci :: post) := wf_tail (wf_append_right pre _ hwf)
    have hwmid := wf_append_left _ _ hw1
    have hwpost : WFToks post := wf_tail (wf_append_right mid _ hw1)
    have e : unlex (pre ++ .tag fl fr oi :: (mid ++ .tag lc rc ci :: post)) =
        unlex pre ++ ((unlexTok (.tag fl fr oi) ++ (unlex mid ++ unlexTok (.tag lc rc ci))) ++ unlex post) := by
      simp [unlex_append, unlex, List.append_assoc]
    rw [e]
    exact case_gen hwpre hpre
      (tagNode_of (by simp) (if_block_match ((node_IF_OPEN _).mpr ⟨fl, fr, oi, p, rfl, ho⟩)
        (ihb mid hwmid hmid) ((node_IF_CLOSE _).mpr ⟨lc, rc, ci, rfl, hc⟩)))
      (by simp [unlexTok]) (ihr post hwpost hpost)
  | ifElse oi p b1 ei b2 ci rest ho _ he _ hc _ ih1 ih2 ihr =>
    intro toks hwf ht
    obtain ⟨pre, fl, fr, post1, rfl, hpre, hpost1⟩ :=
      tokTags_split_two toks [] oi (b1 ++ ei :: (b2 ++ ci :: rest)) (by simpa using ht)
    obtain ⟨mid1, le, re, post2, rfl, hmid1, hpost2⟩ :=
      tokTags_split_two post1 b1 ei (b2 ++ ci :: rest) hpost1
    obtain ⟨mid2, lc, rc, post, rfl, hmid2, hpost⟩ := tokTags_split_two post2 b2 ci rest hpost2
    have hwpre := wf_append_left _ _ hwf
    have hw1 : WFToks (mid1 ++ .tag le re ei :: (mid2 ++ .tag lc rc ci :: post)) :=
      wf_tail (wf_append_right pre _ hwf)
    have hwmid1 := wf_append_left _ _ hw1
    have hw2 : WFToks (mid2 ++ .tag lc rc ci :: post) :=
      wf_tail (wf_append_right mid1 _ hw1)
    have hwmid2 := wf_append_left _ _ hw2
    have hwpost : WFToks post := wf_tail (wf_append_right mid2 _ hw2)
    have e : unlex (pre ++ .tag fl fr oi :: (mid1 ++ .tag le re ei :: (mid2 ++ .tag lc rc ci :: post))) =
        unlex pre ++ ((unlexTok (.tag fl fr oi) ++ (unlex mid1 ++ ((unlexTok (.tag le re ei) ++ unlex mid2) ++
          unlexTok (.tag lc rc ci)))) ++ unlex post) := by
      simp [unlex_append, unlex, List.append_assoc]
    rw [e]
    exact case_gen hwpre hpre
      (tagNode_of (by simp) (if_else_match ((node_IF_OPEN _).mpr ⟨fl, fr, oi, p, rfl, ho⟩)
        (ih1 mid1 hwmid1 hmid1) ((node_ELSE_OPEN _).mpr ⟨le, re, ei, rfl, he⟩)
        (ih2 mid2 hwmid2 hmid2) ((node_IF_CLOSE _).mpr ⟨lc, rc, ci, rfl, hc⟩)))
      (by simp [unlexTok]) (ihr post hwpost hpost)
  | unlessBlk oi p body ci rest ho _ hc _ ihb ihr =>
    intro toks hwf ht
    obtain ⟨pre, fl, fr, post1, rfl, hpre, hpost1⟩ :=
      tokTags_split_two toks [] oi (body ++ ci :: rest) (by simpa using ht)
    obtain ⟨mid, lc, rc, post, rfl, hmid, hpost⟩ := tokTags_split_two post1 body ci rest hpost1
    have hwpre := wf_append_left _ _ hwf
    have hw1 : WFToks (mid ++ .tag lc rc ci :: post) := wf_tail (wf_append_right pre _ hwf)
    have hwmid := wf_append_left _ _ hw1
    have hwpost : WFToks post := wf_tail (wf_append_right mid _ hw1)
    have e : unlex (pre ++ .tag fl fr oi :: (mid ++ .tag lc rc ci :: post)) =
        unlex pre ++ ((unlexTok (.tag fl fr oi) ++ (unlex mid ++ unlexTok (.tag lc rc ci))) ++ unlex post) := by
      simp [unlex_append, unlex, List.append_assoc]
    rw [e]
    exact case_gen hwpre hpre
      (tagNode_of (by simp) (unless_block_match ((node_UNLESS_OPEN _).mpr ⟨fl, fr, oi, p, rfl, ho⟩)
        (ihb mid hwmid hmid) ((node_UNLESS_CLOSE _).mpr ⟨lc, rc, ci, rfl, hc⟩)))
      (by simp [unlexTok]) (ihr post hwpost hpost)
  | eachBlk oi p name body ci rest ho _ hc _ ihb ihr =>
    intro toks hwf ht
    obtain ⟨pre, fl, fr, post1, rfl, hpre, hpost1⟩ :=
      tokTags_split_two toks [] oi (body ++ ci :: rest) (by simpa using ht)
    obtain ⟨mid, lc, rc, post, rfl, hmid, hpost⟩ := tokTags_split_two post1 body ci rest hpost1
    have hwpre := wf_append_left _ _ hwf
    have hw1 : WFToks (mid ++ .tag lc rc ci :: post) := wf_tail (wf_append_right pre _ hwf)
    have hwmid := wf_append_left _ _ hw1
    have hwpost : WFToks post := wf_tail (wf_append_right mid _ hw1)
    have e : unlex (pre ++ .tag fl fr oi :: (mid ++ .tag lc rc ci :: post)) =
        unlex pre ++ ((unlexTok (.tag fl fr oi) ++ (unlex mid ++ unlexTok (.tag lc rc ci))) ++ unlex post) := by
      simp [unlex_append, unlex, List.append_assoc]
    rw [e]
    exact case_gen hwpre hpre
      (tagNode_of (by simp) (each_block_match ((node_EACH_OPEN _).mpr ⟨fl, fr, oi, p, name, rfl, ho⟩)
        (ihb mid hwmid hmid) ((node_EACH_CLOSE _).mpr ⟨lc, rc, ci, rfl, hc⟩)))
      (by simp [unlexTok]) (ihr post hwpost hpost)

/-- 字句規則と文法に合う入力は、文法の値（`bnf.md`）の `TEMPLATE` に合う。 -/
theorem bnf_of_loads {src : String} {nodes : List Node} (h : Loads src nodes) : BnfAccepts src := by
  obtain ⟨toks, items, hwf, hu, htrim, hd⟩ := h
  have ht : tokTags toks = tagsOf items := by
    rw [(trimRel_iff _ _).mp htrim, ← applyTrim_eq_trimSpec, applyTrim_tags]
  have := nodes_of_nodesT (nodesT_of_derives hd) toks hwf ht.symm.symm
  unfold BnfAccepts
  rw [matches_rule (n := "TEMPLATE") rfl]
  unfold_rule
  rw [← hu]
  exact this

end Natsuzora
