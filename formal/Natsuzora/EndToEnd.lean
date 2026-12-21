import Natsuzora.LexProofs
import Natsuzora.ParseBlocks
import Natsuzora.TrimProofs

/-! 全体の性質（`spec/formal.md` の段階 6）：字句、構文、評価の段階をつなぐ。 -/

namespace Natsuzora

theorem lex_error_parse : ∀ (n : Nat) (cs acc : List Char) (out : List Tok) (e : Error),
    lex n cs acc out = .error e → e = .parse := by
  intro n
  induction n with
  | zero => intro cs acc out e h; simp [lex] at h; exact h.symm
  | succ n ih =>
    intro cs acc out e h
    unfold lex at h
    split at h
    · simp at h
    · exact ih _ _ _ _ h
    · rename_i rest _
      cases hs : scanTag rest [] with
      | none => rw [hs] at h; simp at h; exact h.symm
      | some r =>
        obtain ⟨body, rest'⟩ := r
        rw [hs] at h
        dsimp only at h
        exact ih _ _ _ _ h
    · exact ih _ _ _ _ h

theorem tokenize_error_parse (src : String) (e : Error) (h : tokenize src = .error e) : e = .parse :=
  lex_error_parse _ _ _ _ e h

/-- 入力が、字句規則と文法に合う：トークン列に分かれ、trim のあとの項目の列が `Derives` に合う。 -/
def Accepts (src : String) : Prop :=
  ∃ (toks : List Tok) (nodes : List Node),
    WFToksF toks ∧ unlex toks = src.toList ∧ Derives (applyTrim toks) nodes

theorem accepts_iff (src : String) :
    Accepts src ↔ ∃ (toks : List Tok) (nodes : List Node),
      tokenize src = .ok toks ∧ parse (applyTrim toks) = some nodes := by
  constructor
  · rintro ⟨toks, nodes, hw, hu, hd⟩
    exact ⟨toks, nodes, (tokenize_iff src toks).mpr ⟨hw, hu⟩, parse_of_derives hd⟩
  · rintro ⟨toks, nodes, ht, hp⟩
    obtain ⟨hw, hu⟩ := (tokenize_iff src toks).mp ht
    exact ⟨toks, nodes, hw, hu, derives_of_parse hp⟩

/-- 字句規則か文法に合わない入力は、データの検査より先に、構文エラーになる。 -/
theorem render_rejects (src : String) (data : Value) (ps : List (String × String)) (P : Policy)
    (h : ¬ Accepts src) : render src data ps P = .error .parse := by
  cases ht : tokenize src with
  | error e =>
    have := tokenize_error_parse src e ht
    subst this
    simp [render, ht]
  | ok toks =>
    cases hp : parse (applyTrim toks) with
    | none => exact render_parse_error_first src data ps P toks ht hp
    | some nodes =>
      exact absurd ((accepts_iff src).mpr ⟨toks, nodes, ht, hp⟩) h

/-- 文法に合い、出力の文脈の解析に通る入力でも、入力データが連想配列でないか、禁じられた値を含めば、評価の
結果によらず型エラーになる。 -/
theorem render_data_checked (src : String) (data : Value) (ps : List (String × String)) (P : Policy)
    (toks : List Tok) (nodes : List Node) (ht : tokenize src = .ok toks)
    (hp : parse (applyTrim toks) = some nodes) (hk : (analyzeNodes P .data nodes).isSome)
    (hd : data.validRoot = false) : render src data ps P = .error .type :=
  render_data_before_eval src data ps P toks nodes ht hp hk hd

theorem encText_id : ∀ l : List Char, (∀ p q, l ≠ p ++ '{' :: '[' :: q) → encText l = l
  | [], _ => by simp [encText.eq_3]
  | c :: t, h => by
    have hc : ¬(c = '{' ∧ t.head? = some '[') := by
      rintro ⟨rfl, h2⟩
      cases t with
      | nil => simp at h2
      | cons y t' =>
        simp at h2; subst h2
        exact h [] t' (by simp)
    rw [encText_cons_ne c t hc, encText_id t (fun p q hp => h (c :: p) q (by simp [hp]))]

/-- タグも `{[` もないテンプレートの出力は、そのテキストそのものである。 -/
theorem render_plain (s : String) (hne : s ≠ "") (hno : ∀ p q, s.toList ≠ p ++ '{' :: '[' :: q)
    (data : Value) (ps : List (String × String)) (P : Policy) (hk : (htmlFeed P .data s).isSome)
    (hv : data.validRoot = true) :
    render s data ps P = .ok s := by
  have hwf : WFToksF [Tok.text s] := by
    simp only [WFToksF, TokOkF]
    intro h
    apply hne
    rw [← String.ofList_toList (s := s), h]
  have hu : unlex [Tok.text s] = s.toList := by
    simp [unlex, unlexTok, encText_id _ hno]
  have ht := (tokenize_iff s [Tok.text s]).mpr ⟨hwf, hu⟩
  have htrim : applyTrim [Tok.text s] = [Item.text s] := by
    have : s.isEmpty = false := by simpa [String.isEmpty_iff] using hne
    simp [applyTrim, TrimState.step, this]
  have hp : parse [Item.text s] = some [Node.text s] :=
    parse_of_derives (Derives.text s [] [] Derives.nil)
  cases data with
  | obj kvs =>
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hk
    have ha : (analyzeNodes P .data [Node.text s]).isNone = false := by
      simp [analyzeNodes, analyzeNode, hst, bind, Option.bind]
    simp only [render, ht, htrim, hp, ha, Bool.false_eq_true, ite_false]
    simp only [Value.validRoot] at hv
    have hv' : (Value.obj kvs).validRoot = true := hv
    simp only [hv', Bool.not_true, ite_false, Bool.false_eq_true]
    have := renderNodes_texts P (includeStep P ps (fun sk e ns => renderLevel P ps (ps.length) sk e .data ns) [])
      { root := kvs } .data [s]
    simp only [List.map_cons, List.map_nil] at this
    simp only [renderLevel]
    rw [this]
    simp [String.join]
  | _ => simp [Value.validRoot] at hv

end Natsuzora
