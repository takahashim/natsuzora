import Natsuzora.Independent

/-! 出力の文脈の解析（§4.7）と、実際の出力の対応。解析が決めた状態は、出力を `bFeed` で読んだ状態（URL の値の位置を
除く）と一致し、変数展開の位置は、出力でも変数展開を書ける位置である。 -/

namespace Natsuzora

theorem eraseUrl_idem (st : Html) : eraseUrl (eraseUrl st) = eraseUrl st := by
  cases st with
  | tag e i pos => cases pos <;> first | rfl | (rename_i n q k u; cases k <;> rfl)
  | _ => rfl

theorem eraseUrl_of_not_quoted {st : Html}
    (h : ∀ name isEnd n q k u, st ≠ .tag name isEnd (.quoted n q k u)) : eraseUrl st = st := by
  cases st with
  | tag e i pos =>
    cases pos with
    | quoted n q k u => exact absurd rfl (h e i n q k u)
    | _ => rfl
  | _ => rfl

theorem bStep_sim {P : Policy} {st st' : Html} {c : Char} (h : htmlStep P st c = some st') :
    bStep P (eraseUrl st) c = eraseUrl st' := by
  by_cases hq : ∃ name isEnd n q k u, st = .tag name isEnd (.quoted n q k u)
  · obtain ⟨name, isEnd, n, q, k, u, rfl⟩ := hq
    simp only [htmlStep, tagStep] at h
    by_cases hc : (c == quoteChar q) = true
    · simp only [hc, ite_true, Option.some.injEq] at h
      subst h
      cases k <;> simp [bStep, eraseUrl, hc]
    · simp only [hc, Bool.false_eq_true, ite_false] at h
      cases k with
      | url =>
        simp only [beq_self_eq_true, ite_true] at h
        cases hu : urlStep u c with
        | none => simp [hu] at h
        | some u' =>
          simp only [hu, Option.map_some, Option.some.injEq] at h
          subst h
          simp [bStep, eraseUrl, hc]
      | forbidden =>
        have h' : Html.tag name isEnd (TagPos.quoted n q AttrKind.forbidden u) = st' := by simpa using h
        subst h'; simp [bStep, eraseUrl, hc]
      | css =>
        have h' : Html.tag name isEnd (TagPos.quoted n q AttrKind.css u) = st' := by simpa using h
        subst h'; simp [bStep, eraseUrl, hc]
      | plain =>
        have h' : Html.tag name isEnd (TagPos.quoted n q AttrKind.plain u) = st' := by simpa using h
        subst h'; simp [bStep, eraseUrl, hc]
  · have hn : ∀ name isEnd n q k u, st ≠ .tag name isEnd (.quoted n q k u) := by
      intro name isEnd n q k u he; exact hq ⟨name, isEnd, n, q, k, u, he⟩
    rw [eraseUrl_of_not_quoted hn]
    have : bStep P st c = eraseUrl st' := by
      cases st with
      | tag name isEnd pos =>
        cases pos with
        | quoted n q k u => exact absurd rfl (hn name isEnd n q k u)
        | _ => simp only [bStep, h, Option.getD_some]
      | _ => simp only [bStep, h, Option.getD_some]
    exact this

theorem foldlM_sim {P : Policy} (l : List Char) : ∀ {st st' : Html},
    l.foldlM (htmlStep P) st = some st' → l.foldl (bStep P) (eraseUrl st) = eraseUrl st' := by
  induction l with
  | nil => intro st st' h; simp at h; subst h; rfl
  | cons c l ih =>
    intro st st' h
    simp only [List.foldlM_cons] at h
    cases hs : htmlStep P st c with
    | none => simp [hs] at h
    | some s' =>
      simp only [hs, Option.bind_some] at h
      rw [List.foldl_cons, bStep_sim hs]
      exact ih h

/-- テンプレートのテキストを `htmlFeed` で読んだ状態は、出力としてそのテキストを `bFeed` で読んだ状態に一致する
（URL の値の位置を除く）。 -/
theorem bFeed_sim {P : Policy} {st st' : Html} {s : String} (h : htmlFeed P st s = some st') :
    bFeed P (eraseUrl st) s = eraseUrl st' :=
  foldlM_sim _ h

theorem ofNat_lower_ne_lt (c : Char) (h1 : 'A' ≤ c) (h2 : c ≤ 'Z') : Char.ofNat (c.toNat + 32) ≠ '<' := by
  intro h
  have b2 : c.toNat ≤ 90 := UInt32.le_iff_toNat_le.mp (Char.le_def.mp h2)
  have b1 : 65 ≤ c.toNat := UInt32.le_iff_toNat_le.mp (Char.le_def.mp h1)
  have hv : (c.toNat + 32).isValidChar := by
    unfold Nat.isValidChar; left; omega
  have := congrArg Char.toNat h
  simp [Char.ofNat, hv] at this
  have e : (c.toNat + 32) = 60 := this
  omega

/-- `lowerAscii` で `<` になるのは、`<` だけ。 -/
theorem lowerAscii_eq_lt {c : Char} (h : lowerAscii c = '<') : c = '<' := by
  unfold lowerAscii at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact absurd h (ofNat_lower_ne_lt c hc.1 hc.2)
  · exact h

/-- 変数展開を書ける状態で、エスケープした文字を 1 つ読んでも、状態は変わらない。 -/
theorem bStep_fixed {P : Policy} {st : Html} (hv : varPos st = true) {c : Char}
    (h1 : c ≠ '<') (h2 : c ≠ '>') (h3 : c ≠ '"') (h4 : c ≠ '\'') :
    bStep P (eraseUrl st) c = eraseUrl st := by
  cases st with
  | data => simp [bStep, eraseUrl, htmlStep, h1]
  | bogus => simp [bStep, eraseUrl, htmlStep, h2]
  | plaintext => simp [bStep, eraseUrl, htmlStep]
  | raw name k =>
    simp only [varPos, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨rfl, _⟩, _⟩ := hv
    have hl : lowerAscii c ≠ '<' := fun h => h1 (lowerAscii_eq_lt h)
    simp [bStep, eraseUrl, htmlStep, rawStep, hl, h1]
  | tag name isEnd pos =>
    cases pos with
    | quoted n q k u =>
      have hq : (c == quoteChar q) = false := by
        cases q <;> simp [quoteChar, h3, h4]
      cases k <;> simp [bStep, eraseUrl, hq]
    | _ => simp [varPos] at hv
  | tagOpen => simp [varPos] at hv
  | endTagOpen => simp [varPos] at hv
  | markup _ => simp [varPos] at hv
  | comment _ => simp [varPos] at hv

theorem foldl_fixed {P : Policy} (b : Html) (l : List Char) (h : ∀ c ∈ l, bStep P b c = b) :
    l.foldl (bStep P) b = b := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldl_cons, h c (List.mem_cons_self ..)]
    exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd))

/-- 変数展開を書ける状態では、エスケープしたデータを出力しても、状態は変わらない。 -/
theorem bFeed_escape {P : Policy} {st : Html} (hv : varPos st = true) (s : String) :
    bFeed P (eraseUrl st) (escape s) = eraseUrl st := by
  unfold bFeed
  apply foldl_fixed
  intro c hc
  obtain ⟨h1, h2, h3, h4⟩ := escape_no_special s c hc
  exact bStep_fixed hv h1 h2 h3 h4

theorem bFeed_append (P : Policy) (b : Html) (x y : String) :
    bFeed P b (x ++ y) = bFeed P (bFeed P b x) y := by
  simp [bFeed, String.toList_append, List.foldl_append]

theorem varPos_eraseUrl (st : Html) : varPos (eraseUrl st) = varPos st := by
  cases st with
  | tag e i pos =>
    cases pos with
    | quoted n q k u => cases k <;> rfl
    | _ => rfl
  | _ => rfl

theorem eraseUrl_varNext (st : Html) : eraseUrl (varNext st) = eraseUrl st := by
  cases st with
  | tag e i pos =>
    cases pos with
    | quoted n q k u =>
      cases k <;> cases u <;> rfl
    | _ => rfl
  | _ => rfl

theorem joinHtml_erase {a b c : Html} (h : joinHtml a b = some c) :
    eraseUrl a = eraseUrl c ∧ eraseUrl b = eraseUrl c := by
  unfold joinHtml at h
  split at h
  · rename_i hab
    simp only [Option.some.injEq] at h
    subst h
    have : a = b := by simpa using hab
    subst this; exact ⟨rfl, rfl⟩
  · split at h
    · rename_i e i n q u e' i' n' q' u'
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hc
        simp only [Option.some.injEq] at h
        subst h
        simp [eraseUrl]
      · simp at h
    · simp at h

/-! ### 解析の結果の分解 -/

theorem analyzeNodes_cons {P : Policy} {st e : Html} {n : Node} {ns : List Node}
    (h : analyzeNodes P st (n :: ns) = some e) :
    ∃ m, analyzeNode P st n = some m ∧ analyzeNodes P m ns = some e := by
  cases hn : analyzeNode P st n with
  | none => simp [analyzeNodes, hn] at h
  | some m => exact ⟨m, rfl, by simpa [analyzeNodes, hn] using h⟩

theorem afterNode_eq {P : Policy} {st m : Html} {n : Node} (h : analyzeNode P st n = some m) :
    afterNode P st n = m := by
  simp [afterNode, h]

theorem analyzeNode_var {P : Policy} {st e : Html} {p : Path} {m : Modifier}
    (h : analyzeNode P st (.var p m) = some e) : varPos st = true ∧ e = varNext st := by
  simp only [analyzeNode] at h
  split at h
  · rename_i hv; simp only [Option.some.injEq] at h; exact ⟨hv, h.symm⟩
  · simp at h

theorem analyzeNode_text {P : Policy} {st e : Html} {s : String}
    (h : analyzeNode P st (.text s) = some e) : htmlFeed P st s = some e := by
  simpa [analyzeNode] using h

theorem analyzeNode_ifN {P : Policy} {st e : Html} {p : Path} {t : List Node} {b : Option (List Node)}
    (h : analyzeNode P st (.ifN p t b) = some e) :
    ∃ a, analyzeNodes P st t = some a ∧ eraseUrl a = eraseUrl e ∧
      (match b with
        | none => eraseUrl st = eraseUrl e
        | some bl => ∃ bb, analyzeNodes P st bl = some bb ∧ eraseUrl bb = eraseUrl e) := by
  cases b with
  | none =>
    simp only [analyzeNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, a', hst, h⟩ := h
    obtain rfl := Option.some.inj hst
    have := joinHtml_erase h
    exact ⟨a, ha, this.1, this.2⟩
  | some bl =>
    simp only [analyzeNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, bb, hb, h⟩ := h
    have := joinHtml_erase h
    exact ⟨a, ha, this.1, bb, hb, this.2⟩

theorem analyzeNode_unlessN {P : Policy} {st e : Html} {p : Path} {body : List Node}
    (h : analyzeNode P st (.unlessN p body) = some e) :
    ∃ a, analyzeNodes P st body = some a ∧ eraseUrl a = eraseUrl e ∧ eraseUrl st = eraseUrl e := by
  simp only [analyzeNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  have := joinHtml_erase h
  exact ⟨a, ha, this.1, this.2⟩

theorem analyzeNode_eachN {P : Policy} {st e : Html} {p : Path} {name : String} {body : List Node}
    (h : analyzeNode P st (.eachN p name body) = some e) :
    eraseUrl e = eraseUrl st ∧ ∃ a1, analyzeNodes P (eachEntry P st body) body = some a1 ∧
      eraseUrl a1 = eraseUrl (eachEntry P st body) ∧ eraseUrl (eachEntry P st body) = eraseUrl st := by
  simp only [analyzeNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, s1, hs1, a1, ha1, s2, hs2, hite⟩ := h
  have hen : eachEntry P st body = s1 := by simp [eachEntry, ha, hs1]
  split at hite
  · rename_i hs
    simp only [Option.some.injEq] at hite
    subst hite
    have hs' : s2 = s1 := by simpa using hs
    subst hs'
    have h1 := joinHtml_erase hs1
    have h2 := joinHtml_erase hs2
    rw [hen]
    exact ⟨h1.1.symm, a1, ha1, h2.1.trans h2.2.symm |>.symm, h1.1.symm⟩
  · simp at hite

theorem analyzeNode_includeN {P : Policy} {st e : Html} {name : String} {args : List (String × Path)}
    (h : analyzeNode P st (.includeN name args) = some e) : st = .data ∧ e = .data := by
  simp only [analyzeNode] at h
  split at h
  · rename_i hs; simp only [Option.some.injEq] at h; exact ⟨by simpa using hs, h.symm⟩
  · simp at h

/-! ### データの位置 -/

/-- 部品の列を、状態 `b` から読むとき、データの部品（エスケープしたデータ）が、どれも、変数展開を書ける位置にある。 -/
def EscPositions (P : Policy) : Html → List Seg → Prop
  | _, [] => True
  | b, seg :: rest =>
    (match seg with
      | .esc _ => varPos b = true
      | _ => True) ∧ EscPositions P (bFeed P b seg.out) rest

theorem EscPositions.append {P : Policy} {b : Html} {s1 s2 : List Seg}
    (h1 : EscPositions P b s1) (h2 : EscPositions P (bFeed P b (String.join (s1.map Seg.out))) s2) :
    EscPositions P b (s1 ++ s2) := by
  induction s1 generalizing b with
  | nil => simpa [bFeed] using h2
  | cons seg rest ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    simpa [bFeed_append, String.join_cons] using h2

/-- 評価の対象 `j` を、状態 `st` から読んだ解析の結果が、終わりの状態 `e` である。 -/
def Ends (P : Policy) (st : Html) : Judge → Html → Prop
  | .node n, e => analyzeNode P st n = some e
  | .nodes ns, e => analyzeNodes P st ns = some e
  | .each _ body _, e => analyzeNodes P st body = some e ∧ eraseUrl e = eraseUrl st

theorem bFeed_empty (P : Policy) (b : Html) : bFeed P b "" = b := by simp [bFeed]

/-- 解析が決めた文脈は、実際の出力の文脈に一致し（URL の値の位置を除く）、データ（エスケープした部品）は、変数展開を
書ける位置にだけ入る。`unsecure` を使わないときに成り立つ。 -/
theorem output_positions (ps : List (String × String)) (hps : PartialsSafe ps)
    {stack : List String} {env : Env} {st : Html} {j : Judge} {r : Except Error String}
    (h : EvalF P ps stack env st j r) :
    ∀ e, Ends P st j e → JSafe j → ∀ out, r = .ok out →
      ∃ segs : List Seg, out = String.join (segs.map Seg.out) ∧
        (∀ seg ∈ segs, (∃ s, seg = .text s) ∨ ∃ s, seg = .esc s) ∧
        EscPositions P (eraseUrl st) segs ∧ bFeed P (eraseUrl st) out = eraseUrl e := by
  induction h with
  | @text _ _ st s =>
    intro e he _ out hr
    cases hr
    have hf := analyzeNode_text (show analyzeNode P st (.text s) = some e from he)
    exact ⟨[.text s], by simp [Seg.out], by simp, by simp [EscPositions], by
      simpa [Seg.out] using bFeed_sim hf⟩
  | var_unresolved => intro e he hj out hr; cases hr
  | @var_ok _ _ st _ _ _ s _ _ _ _ =>
    intro e he _ out hr
    cases hr
    obtain ⟨hv, rfl⟩ := analyzeNode_var (show analyzeNode P st (.var _ _) = some e from he)
    refine ⟨[.esc s], by simp [Seg.out], by simp, ?_, ?_⟩
    · simp only [EscPositions, and_true]; exact (varPos_eraseUrl st).trans hv
    · rw [bFeed_escape hv, eraseUrl_varNext]
  | var_context => intro e he hj out hr; cases hr
  | var_stringify_error => intro e he hj out hr; cases hr
  | unsecure_unresolved => intro e he hj out hr; cases hr
  | unsecure_ok => intro e he hj out hr; simp [JSafe, NoUnsecureNode] at hj
  | unsecure_stringify_error => intro e he hj out hr; cases hr
  | if_unresolved => intro e he hj out hr; cases hr
  | if_then _ _ _ ih =>
    intro e he hj out hr
    obtain ⟨a, ha, hae, _⟩ := analyzeNode_ifN (show analyzeNode P _ (.ifN _ _ _) = some e from he)
    obtain ⟨segs, ho, hs, hp, hb⟩ := ih a ha
      (by simp only [JSafe, NoUnsecureNode] at hj ⊢; exact hj.1) out hr
    exact ⟨segs, ho, hs, hp, by rw [hb, hae]⟩
  | if_else _ _ _ ih =>
    intro e he hj out hr
    obtain ⟨a, ha, hae, bb, hbb, hbe⟩ := analyzeNode_ifN (show analyzeNode P _ (.ifN _ _ (some _)) = some e from he)
    obtain ⟨segs, ho, hs, hp, hb⟩ := ih bb hbb
      (by simp only [JSafe, NoUnsecureNode, NoUnsecureOpt] at hj ⊢; exact hj.2) out hr
    exact ⟨segs, ho, hs, hp, by rw [hb, hbe]⟩
  | @if_empty _ _ st _ _ _ _ _ =>
    intro e he hj out hr
    cases hr
    obtain ⟨a, ha, hae, hse⟩ := analyzeNode_ifN (show analyzeNode P st (.ifN _ _ none) = some e from he)
    exact ⟨[], by simp, by simp, by simp [EscPositions], by rw [bFeed_empty]; exact hse⟩
  | unless_unresolved => intro e he hj out hr; cases hr
  | @unless_skip _ _ st _ _ _ _ _ =>
    intro e he hj out hr
    cases hr
    obtain ⟨a, ha, hae, hse⟩ := analyzeNode_unlessN (show analyzeNode P st (.unlessN _ _) = some e from he)
    exact ⟨[], by simp, by simp, by simp [EscPositions], by rw [bFeed_empty]; exact hse⟩
  | unless_body _ _ _ ih =>
    intro e he hj out hr
    obtain ⟨a, ha, hae, _⟩ := analyzeNode_unlessN (show analyzeNode P _ (.unlessN _ _) = some e from he)
    obtain ⟨segs, ho, hs, hp, hb⟩ := ih a ha (by simpa [JSafe, NoUnsecureNode] using hj) out hr
    exact ⟨segs, ho, hs, hp, by rw [hb, hae]⟩
  | each_unresolved => intro e he hj out hr; cases hr
  | each_not_array => intro e he hj out hr; cases hr
  | @each_items _ _ st _ _ _ _ _ _ _ ih =>
    intro e he hj out hr
    obtain ⟨heE, a1, ha1, ha1e, hene⟩ := analyzeNode_eachN (show analyzeNode P st (.eachN _ _ _) = some e from he)
    obtain ⟨segs, ho, hs, hp, hb⟩ := ih a1 ⟨ha1, ha1e⟩ (by simpa [JSafe, NoUnsecureNode] using hj) out hr
    rw [hene] at hp hb
    exact ⟨segs, ho, hs, hp, by rw [hb, ha1e, hene, heE]⟩
  | include_cycle => intro e he hj out hr; cases hr
  | include_missing => intro e he hj out hr; cases hr
  | include_syntax => intro e he hj out hr; cases hr
  | include_args_error => intro e he hj out hr; cases hr
  | include_context => intro e he hj out hr; cases hr
  | @include_ok stack env st name args src body bound r hc hl hb hk ha hr' ih =>
    intro e he hj out hr
    obtain ⟨rfl, rfl⟩ := analyzeNode_includeN (show analyzeNode P st (.includeN _ _) = some e from he)
    have hk' : analyzeNodes P .data body = some .data := by simpa [partialOk] using hk
    have hsafe : JSafe (.nodes body) := by
      simpa [JSafe] using hps name src body (lookup_mem_pair ps name src hl) hb
    exact ih .data hk' hsafe out hr
  | @nodes_nil _ _ st =>
    intro e he _ out hr
    cases hr
    have : st = e := by simpa [Ends, analyzeNodes] using he
    subst this
    exact ⟨[], by simp, by simp, by simp [EscPositions], by rw [bFeed_empty]⟩
  | @nodes_cons_ok _ _ st n ns a b _ _ ih1 ih2 =>
    intro e he hj out hr
    cases hr
    obtain ⟨m, hm, hrest⟩ := analyzeNodes_cons (show analyzeNodes P st (n :: ns) = some e from he)
    have hj' : JSafe (.node n) ∧ JSafe (.nodes ns) := by
      simpa only [JSafe, NoUnsecureNodes] using hj
    obtain ⟨s1, o1, t1, p1, f1⟩ := ih1 m hm hj'.1 a rfl
    rw [afterNode_eq hm] at ih2
    obtain ⟨s2, o2, t2, p2, f2⟩ := ih2 e hrest hj'.2 b rfl
    refine ⟨s1 ++ s2, by rw [join_segs_append, ← o1, ← o2], ?_, ?_, ?_⟩
    · intro seg hseg
      rcases List.mem_append.mp hseg with hs | hs
      · exact t1 seg hs
      · exact t2 seg hs
    · refine p1.append ?_
      rw [← o1, f1]; exact p2
    · rw [bFeed_append, f1]; exact f2
  | nodes_cons_head_error => intro e he hj out hr; cases hr
  | nodes_cons_tail_error => intro e he hj out hr; cases hr
  | @each_nil _ _ st _ _ =>
    intro e he _ out hr
    cases hr
    exact ⟨[], by simp, by simp, by simp [EscPositions], by rw [bFeed_empty]; exact he.2.symm⟩
  | each_shadow => intro e he hj out hr; cases hr
  | @each_cons_ok _ _ st name body it its a b _ _ _ ih1 ih2 =>
    intro e he hj out hr
    cases hr
    have hj' : JSafe (.nodes body) := by simpa [JSafe] using hj
    obtain ⟨s1, o1, t1, p1, f1⟩ := ih1 e he.1 hj' a rfl
    obtain ⟨s2, o2, t2, p2, f2⟩ := ih2 e he hj b rfl
    refine ⟨s1 ++ s2, by rw [join_segs_append, ← o1, ← o2], ?_, ?_, ?_⟩
    · intro seg hseg
      rcases List.mem_append.mp hseg with hs | hs
      · exact t1 seg hs
      · exact t2 seg hs
    · refine p1.append ?_
      rw [← o1, f1, he.2]; exact p2
    · rw [bFeed_append, f1, he.2]; exact f2.trans he.2
  | each_cons_head_error => intro e he hj out hr; cases hr
  | each_cons_tail_error => intro e he hj out hr; cases hr

/-- 描画が成功したとき、データの部品は、どれも、変数展開を書ける位置（§4.7.5）に入っている。出力を、先頭から
`bFeed` で読んだ状態で測る。`unsecure` を使わないテンプレートについて成り立つ。 -/
theorem renderPositions {src : String} {data : Value} {ps : List (String × String)} {out : String}
    (hps : PartialsSafe ps) (hj : ∀ nodes, Loads src nodes → NoUnsecureNodes nodes)
    (h : render src data ps P = .ok out) :
    ∃ segs : List Seg, out = String.join (segs.map Seg.out) ∧
      (∀ seg ∈ segs, (∃ s, seg = .text s) ∨ ∃ s, seg = .esc s) ∧ EscPositions P .data segs := by
  have hspec := (render_iff_I src data ps P (.ok out)).mp h
  generalize ho : Outcome.ok out = o at hspec
  cases hspec with
  | reject => cases ho
  | context => cases ho
  | bad_data => cases ho
  | run nodes kvs r hl hk hd hv he =>
    obtain ⟨e, he'⟩ := Option.isSome_iff_exists.mp hk
    cases r with
    | error _ => cases ho
    | ok o' =>
      simp only [toOutcome, Outcome.ok.injEq] at ho
      obtain ⟨segs, ho2, ht, hp, _⟩ := output_positions ps hps (eval_backward he) e he'
        (by simpa [JSafe] using hj nodes hl) o' rfl
      exact ⟨segs, ho ▸ ho2, ht, hp⟩

end Natsuzora
