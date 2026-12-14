
import Natsuzora.ContextValue

/-! 方針を締めたときの単調性（§4.7.7）。

方針 `P'` が `P` より厳しいとは、どの要素と属性でも、`P'` での分類が `P` での分類より厳しく（`kindLE`）、許すスキームが
`P` の部分集合であること。分類の厳しさは、禁止と、値の読み方（CSS、URL）を保つ。禁止にしても、URL として読む属性は、
禁止の URL になり、テンプレートのテキストへの制限は緩まない（spec.md §4.7.7）。このとき、`P'` で成功する描画は、同じ出力で
`P` でも成功する。 -/

namespace Natsuzora

/-- 分類の厳しさ。普通は、どれよりも緩い。CSS は CSS か禁止、URL は URL か禁止の URL へ進める。 -/
def kindLE : AttrKind → AttrKind → Bool
  | .plain, _ => true
  | .css, .css => true
  | .css, .forbidden => true
  | .url, .url => true
  | .url, .forbiddenUrl => true
  | .forbidden, .forbidden => true
  | .forbiddenUrl, .forbiddenUrl => true
  | _, _ => false

/-- `P'` は、`P` より厳しい（か、同じ）。 -/
def Tighter (P' P : Policy) : Prop :=
  (∀ e n, kindLE (attrKind P e n) (attrKind P' e n) = true) ∧ ∀ a ∈ P'.schemes, a ∈ P.schemes

/-- 厳しい方針の状態 `st'` と、元の方針の状態 `st` の対応。属性の値の中では、分類は、それぞれの方針が要素と属性名から決める
もので、値の位置は、元の方針が追う場合（`kindTracks`）に限って、同じ。追わない場合は、値の始まりのまま。 -/
def Sim (P' P : Policy) : Html → Html → Prop
  | .tag e i (.quoted n q k' u'), s =>
    ∃ k u, s = .tag e i (.quoted n q k u) ∧ k' = attrKind P' e n ∧ k = attrKind P e n ∧
      (kindTracks k = true → u = u') ∧ (kindTracks k = false → u = .head [])
  | a', s => s = a'

theorem Sim_fun {P' P : Policy} {a s t : Html} (h1 : Sim P' P a s) (h2 : Sim P' P a t) : s = t := by
  cases a with
  | tag e i pos =>
    cases pos with
    | quoted n q k' u' =>
      obtain ⟨k, u, rfl, _, hk, ht, hf⟩ := h1
      obtain ⟨k2, u2, rfl, _, hk2, ht2, hf2⟩ := h2
      have : k = k2 := by rw [hk, hk2]
      subst this
      cases hkt : kindTracks k with
      | true => rw [ht hkt, ht2 hkt]
      | false => rw [hf hkt, hf2 hkt]
    | _ => exact h1.trans h2.symm
  | _ => exact h1.trans h2.symm

theorem Sim_of_nonquoted {P' P : Policy} {a : Html}
    (h : ¬ ∃ e i n q k u, a = .tag e i (.quoted n q k u)) : Sim P' P a a := by
  cases a with
  | tag e i pos =>
    cases pos with
    | quoted n q k u => exact absurd ⟨e, i, n, q, k, u, rfl⟩ h
    | _ => rfl
  | _ => rfl

theorem Sim_nonquoted_eq {P' P : Policy} {a s : Html}
    (h : ¬ ∃ e i n q k u, a = .tag e i (.quoted n q k u)) (hs : Sim P' P a s) : s = a := by
  cases a with
  | tag e i pos =>
    cases pos with
    | quoted n q k u => exact absurd ⟨e, i, n, q, k, u, rfl⟩ h
    | _ => exact hs
  | _ => exact hs

/-- 引用符で囲んだ値の状態に入るのは、同じ値の中からか、値の開始から。 -/
theorem tagStep_quoted_source {P : Policy} {name : List Char} {isEnd : Bool} {pos : TagPos} {c : Char}
    {e : List Char} {i : Bool} {n : List Char} {q : Quote} {k : AttrKind} {u : UrlPos}
    (h : tagStep P name isEnd pos c = some (.tag e i (.quoted n q k u))) :
    (∃ u0, pos = .quoted n q k u0 ∧ e = name ∧ i = isEnd) ∨
      (pos = .beforeValue n ∧ k = attrKind P name n ∧ u = .head [] ∧ e = name ∧ i = isEnd) := by
  cases pos with
  | name =>
    simp only [tagStep] at h
    repeat' split at h
    all_goals simp [closeTag_ne_tag] at h
    all_goals exact absurd h (closeTag_ne_tag _ _ _ _ _)
  | between =>
    simp only [tagStep, Option.some.injEq] at h
    exact absurd h (betweenStep_ne_tagq _ _ _ _ _ _ _ _ _)
  | attrName a =>
    simp only [tagStep] at h
    repeat' split at h
    all_goals simp [closeTag_ne_tag] at h
    all_goals exact absurd h (closeTag_ne_tag _ _ _ _ _)
  | afterAttrName a =>
    simp only [tagStep] at h
    repeat' split at h
    all_goals simp [closeTag_ne_tag] at h
    all_goals exact absurd h (closeTag_ne_tag _ _ _ _ _)
  | beforeValue a =>
    simp only [tagStep] at h
    repeat' split at h
    all_goals simp [closeTag_ne_tag] at h
    all_goals right
    all_goals obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    all_goals subst h1 h2 h3 h4 h6
    all_goals exact ⟨rfl, h5.symm, rfl, rfl, rfl⟩
  | quoted a q' k0 u0 =>
    simp only [tagStep] at h
    repeat' split at h
    all_goals simp at h
    all_goals first
      | (obtain ⟨_, _, h1, h2, h3, h4, h5, h6⟩ := h; subst h1 h2 h3 h4 h5 h6; left; exact ⟨u0, rfl, rfl, rfl⟩)
      | (obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; subst h1 h2 h3 h4 h5 h6; left; exact ⟨u0, rfl, rfl, rfl⟩)
  | unquoted =>
    simp only [tagStep] at h
    repeat' split at h
    all_goals simp [closeTag_ne_tag] at h
    all_goals exact absurd h (closeTag_ne_tag _ _ _ _ _)

theorem kindLE_tracks {k k' : AttrKind} (h : kindLE k k' = true) (ht : kindTracks k = true) :
    kindTracks k' = true := by
  cases k <;> cases k' <;> simp_all [kindLE, kindTracks]

theorem htmlStep_policy_free {P' P : Policy} {st : Html} (hn : ∀ name isEnd pos, st ≠ .tag name isEnd pos)
    (c : Char) : htmlStep P' st c = htmlStep P st c := by
  cases st with
  | tag name isEnd pos => exact absurd rfl (hn name isEnd pos)
  | markup d => cases d <;> rfl
  | _ => rfl

theorem tagStep_policy_free {P' P : Policy} {name : List Char} {isEnd : Bool} {pos : TagPos}
    (h1 : ∀ a, pos ≠ .beforeValue a) (h2 : ∀ a q k u, pos ≠ .quoted a q k u) (c : Char) :
    tagStep P' name isEnd pos c = tagStep P name isEnd pos c := by
  cases pos with
  | beforeValue a => exact absurd rfl (h1 a)
  | quoted a q k u => exact absurd rfl (h2 a q k u)
  | _ => simp [tagStep]

/-- 厳しい方針の 1 文字の遷移は、元の方針でも起き、状態の対応は保たれる。 -/
theorem htmlStep_sim {P' P : Policy} (ht : Tighter P' P) {st' st s1' : Html} {c : Char}
    (hs : Sim P' P st' st) (h : htmlStep P' st' c = some s1') :
    ∃ s1, htmlStep P st c = some s1 ∧ Sim P' P s1' s1 := by
  by_cases hq : ∃ e i n q k' u', st' = .tag e i (.quoted n q k' u')
  · obtain ⟨e, i, n, q, k', u', rfl⟩ := hq
    obtain ⟨k, u, rfl, hk', hk, htr, hfl⟩ := hs
    have hle : kindLE k k' = true := by rw [hk, hk']; exact ht.1 e n
    by_cases hc : (c == quoteChar q) = true
    · simp only [htmlStep, tagStep, hc, ite_true, Option.some.injEq] at h
      subst h
      refine ⟨_, by simp [htmlStep, tagStep, hc], Sim_of_nonquoted (by simp)⟩
    · by_cases hk't : kindTracks k' = true
      · simp only [htmlStep, tagStep, hc, Bool.false_eq_true, ite_false, hk't, ite_true] at h
        cases hu : urlStep u' c with
        | none => rw [hu] at h; simp at h
        | some u1 =>
          rw [hu] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          by_cases hkt : kindTracks k = true
          · refine ⟨.tag e i (.quoted n q k u1), ?_, ?_⟩
            · simp only [htmlStep, tagStep, hc, Bool.false_eq_true, ite_false, hkt, ite_true]
              rw [htr hkt, hu]; rfl
            · exact ⟨k, u1, rfl, hk', hk, fun _ => rfl, fun h => absurd h (by simp [hkt])⟩
          · have hkt' : kindTracks k = false := by simpa using hkt
            refine ⟨.tag e i (.quoted n q k u), ?_, ?_⟩
            · simp [htmlStep, tagStep, hc, hkt']
            · exact ⟨k, u, rfl, hk', hk, fun h => absurd h (by simp [hkt']), hfl⟩
      · have hk't' : kindTracks k' = false := by simpa using hk't
        have hkt' : kindTracks k = false := by
          cases hkt : kindTracks k with
          | false => rfl
          | true => exact absurd (kindLE_tracks hle hkt) hk't
        simp only [htmlStep, tagStep, hc, Bool.false_eq_true, ite_false, hk't', Option.some.injEq] at h
        subst h
        refine ⟨.tag e i (.quoted n q k u), ?_, ?_⟩
        · simp [htmlStep, tagStep, hc, hkt']
        · exact ⟨k, u, rfl, hk', hk, fun h => absurd h (by simp [hkt']), hfl⟩
  · have hst := Sim_nonquoted_eq hq hs
    subst hst
    by_cases htg : ∃ name isEnd pos, st = .tag name isEnd pos
    · obtain ⟨name, isEnd, pos, rfl⟩ := htg
      cases pos with
      | quoted a q k u => exact absurd ⟨name, isEnd, a, q, k, u, rfl⟩ hq
      | beforeValue a =>
        simp only [htmlStep] at h
        by_cases h1 : isHtmlWs c = true
        · simp only [tagStep, h1, ite_true, Option.some.injEq] at h
          subst h
          exact ⟨_, by simp [htmlStep, tagStep, h1], Sim_of_nonquoted (by simp)⟩
        · by_cases h2 : (c == '"') = true
          · simp only [tagStep, h1, Bool.false_eq_true, ite_false, h2, ite_true, Option.some.injEq] at h
            subst h
            exact ⟨.tag name isEnd (.quoted a .dq (attrKind P name a) (.head [])),
              by simp [htmlStep, tagStep, h1, h2],
              ⟨attrKind P name a, .head [], rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩⟩
          · by_cases h3 : (c == '\'') = true
            · simp only [tagStep, h1, h2, Bool.false_eq_true, ite_false, h3, ite_true, Option.some.injEq] at h
              subst h
              exact ⟨.tag name isEnd (.quoted a .sq (attrKind P name a) (.head [])),
                by simp [htmlStep, tagStep, h1, h2, h3],
                ⟨attrKind P name a, .head [], rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩⟩
            · by_cases h4 : (c == '>') = true
              · simp only [tagStep, h1, h2, h3, Bool.false_eq_true, ite_false, h4, ite_true,
                  Option.some.injEq] at h
                subst h
                refine ⟨closeTag name isEnd, by simp [htmlStep, tagStep, h1, h2, h3, h4], Sim_of_nonquoted ?_⟩
                rintro ⟨e, i, n, q, k, u, he⟩
                exact closeTag_ne_tag _ _ _ _ _ he
              · simp only [tagStep, h1, h2, h3, h4, Bool.false_eq_true, ite_false, Option.some.injEq] at h
                subst h
                exact ⟨_, by simp [htmlStep, tagStep, h1, h2, h3, h4], Sim_of_nonquoted (by simp)⟩
      | name | between | attrName a | afterAttrName a | unquoted =>
        all_goals
          simp only [htmlStep] at h
          rw [tagStep_policy_free (P := P) (by simp) (by simp)] at h
          refine ⟨s1', by simpa [htmlStep] using h, Sim_of_nonquoted ?_⟩
          rintro ⟨e, i, n, q, k, u, he⟩
          rcases tagStep_quoted_source (by rw [he] at h; exact h) with ⟨u0, hpos, _⟩ | ⟨hpos, _⟩ <;> cases hpos
    · have hn : ∀ name isEnd pos, st ≠ .tag name isEnd pos := fun name isEnd pos he => htg ⟨name, isEnd, pos, he⟩
      rw [htmlStep_policy_free (P := P) hn] at h
      refine ⟨s1', h, Sim_of_nonquoted ?_⟩
      rintro ⟨e, i, n, q, k, u, he⟩
      have := htmlStep_nontag hn h e i _ he
      rcases this with h1 | h1 <;> cases h1

theorem foldlM_sim' {P' P : Policy} (ht : Tighter P' P) (l : List Char) : ∀ {st' st e' : Html},
    Sim P' P st' st → l.foldlM (htmlStep P') st' = some e' →
      ∃ e, l.foldlM (htmlStep P) st = some e ∧ Sim P' P e' e := by
  induction l with
  | nil => intro st' st e' hs h; simp at h; subst h; exact ⟨st, by simp, hs⟩
  | cons c l ih =>
    intro st' st e' hs h
    simp only [List.foldlM_cons] at h
    cases h1 : htmlStep P' st' c with
    | none => simp [h1] at h
    | some s1' =>
      simp only [h1, Option.bind_some] at h
      obtain ⟨s1, hs1, hsim⟩ := htmlStep_sim ht hs h1
      obtain ⟨e, he, hse⟩ := ih hsim h
      exact ⟨e, by simp [List.foldlM_cons, hs1, he], hse⟩

theorem htmlFeed_sim {P' P : Policy} (ht : Tighter P' P) {st' st e' : Html} {s : String}
    (hs : Sim P' P st' st) (h : htmlFeed P' st' s = some e') :
    ∃ e, htmlFeed P st s = some e ∧ Sim P' P e' e :=
  foldlM_sim' ht s.toList hs h

theorem varPos_sim {P' P : Policy} {st' st : Html} (hs : Sim P' P st' st) (h : varPos st' = true)
    (hle : ∀ e n, kindLE (attrKind P e n) (attrKind P' e n) = true) : varPos st = true := by
  by_cases hq : ∃ e i n q k' u', st' = .tag e i (.quoted n q k' u')
  · obtain ⟨e, i, n, q, k', u', rfl⟩ := hq
    obtain ⟨k, u, rfl, hk', hk, _, _⟩ := hs
    have key : kindLE k k' = true := by rw [hk, hk']; exact hle e n
    clear hle hk hk'
    cases k <;> cases k' <;> simp [varPos, kindLE] at key h ⊢
  · rw [Sim_nonquoted_eq hq hs]; exact h

theorem schemeOk_sub {P' P : Policy} (hsub : ∀ a ∈ P'.schemes, a ∈ P.schemes) {sch : List Char}
    (hs : schemeOk P' sch = true) : schemeOk P sch = true := by
  simp only [schemeOk, Bool.and_eq_true] at hs ⊢
  refine ⟨hs.1, ?_⟩
  have := hs.2
  simp only [inNames, List.any_eq_true] at this ⊢
  obtain ⟨a, ha, hb⟩ := this
  exact ⟨a, hsub a ha, hb⟩

theorem urlOk_sub {P' P : Policy} (hsub : ∀ a ∈ P'.schemes, a ∈ P.schemes) {pre : Option (List Char)}
    {s : String} (hu : urlOk P' pre s = true) : urlOk P pre s = true := by
  cases pre with
  | none => simpa [urlOk] using hu
  | some p =>
    unfold urlOk at hu ⊢
    simp only at hu ⊢
    split at hu
    · exact schemeOk_sub hsub hu
    · rfl

theorem varOk_true_of_nonquoted {P : Policy} {st : Html} {s : String}
    (hq : ¬ ∃ e i n q k u, st = .tag e i (.quoted n q k u)) : varOk P st s = true := by
  cases st with
  | tag e i pos =>
    cases pos with
    | quoted n q k u => exact absurd ⟨e, i, n, q, k, u, rfl⟩ hq
    | _ => simp [varOk]
  | _ => simp [varOk]

theorem varOk_sim {P' P : Policy} (ht : Tighter P' P) {st' st : Html} {s : String}
    (hs : Sim P' P st' st) (hp : varPos st' = true) (hv : varOk P' st' s = true) :
    varOk P st s = true := by
  by_cases hq : ∃ e i n q k' u', st' = .tag e i (.quoted n q k' u')
  · obtain ⟨e, i, n, q, k', u', rfl⟩ := hq
    obtain ⟨k, u, rfl, hk', hk, htr, hfl⟩ := hs
    have key : kindLE k k' = true := by rw [hk, hk']; exact ht.1 e n
    clear hk hk'
    cases k' with
    | forbidden => simp [varPos] at hp
    | forbiddenUrl => simp [varPos] at hp
    | css =>
      cases k <;> simp [kindLE] at key <;> simp [varOk] at hv ⊢ <;> exact hv
    | plain =>
      cases k <;> simp [kindLE] at key
      simp [varOk]
    | url =>
      cases k with
      | url =>
        have hu := htr (by simp [kindTracks])
        subst hu
        cases u with
        | head p => exact urlOk_sub ht.2 (by simpa [varOk] using hv)
        | afterData => exact urlOk_sub ht.2 (by simpa [varOk] using hv)
        | done => simp [varOk]
      | plain => simp [varOk]
      | _ => simp [kindLE] at key
  · rw [Sim_nonquoted_eq hq hs]
    exact varOk_true_of_nonquoted hq

theorem varNext_sim {P' P : Policy} (ht : Tighter P' P) {st' st : Html} (hs : Sim P' P st' st)
    (hp : varPos st' = true) :
    Sim P' P (varNext st') (varNext st) := by
  by_cases hq : ∃ e i n q k' u', st' = .tag e i (.quoted n q k' u')
  · obtain ⟨e, i, n, q, k', u', rfl⟩ := hq
    obtain ⟨k, u, rfl, hk', hk, htr, hfl⟩ := hs
    have key : kindLE k k' = true := by rw [hk, hk']; exact ht.1 e n
    cases k' with
    | forbidden => simp [varPos] at hp
    | forbiddenUrl => simp [varPos] at hp
    | css =>
      cases k <;> simp [kindLE] at key <;> exact ⟨_, u, rfl, hk', hk, htr, hfl⟩
    | plain =>
      cases k <;> simp [kindLE] at key
      exact ⟨_, u, rfl, hk', hk, htr, hfl⟩
    | url =>
      cases k with
      | url =>
        have hu := htr (by simp [kindTracks])
        subst hu
        cases u with
        | head p => exact ⟨.url, .afterData, rfl, hk', hk, fun _ => rfl, fun h => absurd h (by simp [kindTracks])⟩
        | afterData => exact ⟨.url, .afterData, rfl, hk', hk, htr, hfl⟩
        | done => exact ⟨.url, .done, rfl, hk', hk, htr, hfl⟩
      | plain =>
        cases u' with
        | head p => exact ⟨.plain, u, rfl, hk', hk, fun h => absurd h (by simp [kindTracks]), hfl⟩
        | afterData => exact ⟨.plain, u, rfl, hk', hk, fun h => absurd h (by simp [kindTracks]), hfl⟩
        | done => exact ⟨.plain, u, rfl, hk', hk, fun h => absurd h (by simp [kindTracks]), hfl⟩
      | _ => simp [kindLE] at key
  · rw [Sim_nonquoted_eq hq hs]
    have : varNext st' = st' := by
      cases st' with
      | tag e i pos =>
        cases pos with
        | quoted n q k u => exact absurd ⟨e, i, n, q, k, u, rfl⟩ hq
        | _ => rfl
      | _ => rfl
    rw [this]; exact Sim_of_nonquoted hq

theorem joinHtml_self (a : Html) : joinHtml a a = some a := by simp [joinHtml]

theorem joinHtml_sim {P' P : Policy} {a' b' c' a b : Html} (ha : Sim P' P a' a) (hb : Sim P' P b' b)
    (h : joinHtml a' b' = some c') : ∃ c, joinHtml a b = some c ∧ Sim P' P c' c := by
  unfold joinHtml at h
  split at h
  · rename_i hab
    simp only [Option.some.injEq] at h; subst h
    have : a' = b' := by simpa using hab
    subst this
    have : a = b := Sim_fun ha hb
    subst this
    exact ⟨a, joinHtml_self a, ha⟩
  · split at h
    · rename_i e i n q k' u1 e' i' n' q' k'' u2 hneg
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨⟨⟨ht, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hc
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨k, ua, rfl, hk1, hk, hta, hfa⟩ := ha
        obtain ⟨k2, ub, rfl, hk1', hk2, htb, hfb⟩ := hb
        have hkk : k = k2 := by rw [hk, hk2]
        subst hkk
        cases hkt : kindTracks k with
        | true =>
          have hne : u1 ≠ u2 := fun h => hneg (by simp [h])
          have hne' : ua ≠ ub := fun h => hne (by rw [← hta hkt, ← htb hkt]; exact h)
          refine ⟨.tag e i (.quoted n q k .afterData), ?_, ?_⟩
          · simp [joinHtml, hkt, hne']
          · exact ⟨k, .afterData, rfl, hk1, hk, fun _ => rfl, fun h => absurd h (by simp [hkt])⟩
        | false =>
          have h1 := hfa hkt
          have h2 := hfb hkt
          subst h1; subst h2
          refine ⟨.tag e i (.quoted n q k (.head [])), joinHtml_self _, ?_⟩
          exact ⟨k, .head [], rfl, hk1, hk, fun h => absurd h (by simp [hkt]), fun _ => rfl⟩
      · simp at h
    · simp at h

/-! ### 解析の持ち上げ -/

theorem analyzeNode_ifN_intro {P : Policy} {st e a : Html} {p : Path} {t : List Node}
    {b : Option (List Node)} (ha : analyzeNodes P st t = some a)
    (hb : match b with
      | none => joinHtml a st = some e
      | some bl => ∃ bb, analyzeNodes P st bl = some bb ∧ joinHtml a bb = some e) :
    analyzeNode P st (.ifN p t b) = some e := by
  cases b with
  | none => simp [analyzeNode, ha, hb]
  | some bl =>
    obtain ⟨bb, hbb, hj⟩ := hb
    simp [analyzeNode, ha, hbb, hj]

theorem analyzeNode_unlessN_intro {P : Policy} {st e a : Html} {p : Path} {body : List Node}
    (ha : analyzeNodes P st body = some a) (hj : joinHtml a st = some e) :
    analyzeNode P st (.unlessN p body) = some e := by
  simp [analyzeNode, ha, hj]

theorem analyzeNode_eachN_intro {P : Policy} {st s1 a a1 : Html} {p : Path} {name : String}
    {body : List Node} (ha : analyzeNodes P st body = some a) (hj : joinHtml st a = some s1)
    (ha1 : analyzeNodes P s1 body = some a1) (hj1 : joinHtml s1 a1 = some s1) :
    analyzeNode P st (.eachN p name body) = some s1 := by
  simp [analyzeNode, ha, hj, ha1, hj1]

mutual
  theorem analyzeNode_sim {P' P : Policy} (ht : Tighter P' P) :
      ∀ (n : Node) {st' st e' : Html}, Sim P' P st' st → analyzeNode P' st' n = some e' →
        ∃ e, analyzeNode P st n = some e ∧ Sim P' P e' e
    | .text s, st', st, e', hs, h => by
      obtain ⟨e, he, hse⟩ := htmlFeed_sim ht hs (analyzeNode_text h)
      exact ⟨e, by simpa [analyzeNode] using he, hse⟩
    | .var p m, st', st, e', hs, h => by
      obtain ⟨hv, rfl⟩ := analyzeNode_var h
      have hv2 := varPos_sim hs hv ht.1
      exact ⟨varNext st, by simp [analyzeNode, hv2], varNext_sim ht hs hv⟩
    | .unsecure p, st', st, e', hs, h => by
      simp only [analyzeNode] at h
      split at h
      · rename_i hd
        simp only [Option.some.injEq] at h; subst h
        have : st' = .data := by simpa using hd
        subst this
        have : st = .data := hs
        subst this
        exact ⟨.data, by simp [analyzeNode], rfl⟩
      · simp at h
    | .ifN p t b, st', st, e', hs, h => by
      obtain ⟨a', ha', hb'⟩ := analyzeNode_ifN' h
      obtain ⟨a, ha, hsa⟩ := analyzeNodes_sim ht t hs ha'
      cases b with
      | none =>
        obtain ⟨c, hc, hsc⟩ := joinHtml_sim hsa hs hb'
        exact ⟨c, analyzeNode_ifN_intro ha hc, hsc⟩
      | some bl =>
        obtain ⟨bb', hbb', hj'⟩ := hb'
        obtain ⟨bb, hbb, hsb⟩ := analyzeNodes_sim ht bl hs hbb'
        obtain ⟨c, hc, hsc⟩ := joinHtml_sim hsa hsb hj'
        exact ⟨c, analyzeNode_ifN_intro ha ⟨bb, hbb, hc⟩, hsc⟩
    | .unlessN p body, st', st, e', hs, h => by
      obtain ⟨a', ha', hj'⟩ := analyzeNode_unlessN' h
      obtain ⟨a, ha, hsa⟩ := analyzeNodes_sim ht body hs ha'
      obtain ⟨c, hc, hsc⟩ := joinHtml_sim hsa hs hj'
      exact ⟨c, analyzeNode_unlessN_intro ha hc, hsc⟩
    | .eachN p name body, st', st, e', hs, h => by
      obtain ⟨a', a1', ha', hj', ha1', hj1', rfl⟩ := analyzeNode_eachN' h
      obtain ⟨a, ha, hsa⟩ := analyzeNodes_sim ht body hs ha'
      obtain ⟨s1, hs1, hss1⟩ := joinHtml_sim hs hsa hj'
      obtain ⟨a1, ha1, hsa1⟩ := analyzeNodes_sim ht body hss1 ha1'
      obtain ⟨s2, hs2, hss2⟩ := joinHtml_sim hss1 hsa1 hj1'
      have hss : s1 = s2 := Sim_fun hss1 hss2
      subst hss
      exact ⟨s1, analyzeNode_eachN_intro ha hs1 ha1 hs2, hss1⟩
    | .includeN name args, st', st, e', hs, h => by
      obtain ⟨rfl, rfl⟩ := analyzeNode_includeN h
      have : st = .data := hs
      subst this
      exact ⟨.data, by simp [analyzeNode], rfl⟩

  theorem analyzeNodes_sim {P' P : Policy} (ht : Tighter P' P) :
      ∀ (ns : List Node) {st' st e' : Html}, Sim P' P st' st → analyzeNodes P' st' ns = some e' →
        ∃ e, analyzeNodes P st ns = some e ∧ Sim P' P e' e
    | [], st', st, e', hs, h => by
      simp only [analyzeNodes, Option.some.injEq] at h
      subst h
      exact ⟨st, by simp [analyzeNodes], hs⟩
    | n :: ns, st', st, e', hs, h => by
      obtain ⟨m', hm', hrest'⟩ := analyzeNodes_cons h
      obtain ⟨m, hm, hsm⟩ := analyzeNode_sim ht n hs hm'
      obtain ⟨e, he, hse⟩ := analyzeNodes_sim ht ns hsm hrest'
      exact ⟨e, by simp [analyzeNodes, hm, he], hse⟩
end

/-- 評価の対象 `j` を状態 `st` から読む解析が、成功する。 -/
def OkJ (P : Policy) (st : Html) : Judge → Prop
  | .node n => (analyzeNode P st n).isSome = true
  | .nodes ns => (analyzeNodes P st ns).isSome = true
  | .each _ body _ => (analyzeNodes P st body).isSome = true

theorem partialOk_tighter {P' P : Policy} (ht : Tighter P' P) {body : List Node}
    (h : partialOk P' body = true) : partialOk P body = true := by
  have h1 : analyzeNodes P' .data body = some .data := by simpa [partialOk] using h
  obtain ⟨e, he, hse⟩ := analyzeNodes_sim ht body (show Sim P' P .data .data from rfl) h1
  have : e = .data := hse
  subst this
  simpa [partialOk] using he

/-- 厳しい方針で成功する評価は、元の方針でも、対応する状態から、同じ出力で成功する。 -/
theorem eval_tighter {P' P : Policy} (ht : Tighter P' P) (ps : List (String × String))
    {stack : List String} {env : Env} {st' : Html} {j : Judge} {r : Except Error String}
    (he : EvalF P' ps stack env st' j r) :
    ∀ st, Sim P' P st' st → OkJ P' st' j → ∀ out, r = .ok out →
      EvalF P ps stack env st j (.ok out) := by
  induction he with
  | text => intro st hs hk out hr; cases hr; exact EvalF.text
  | var_unresolved => intro st hs hk out hr; cases hr
  | var_ok h hs' hp hc =>
    intro st hs hk out hr; cases hr
    exact EvalF.var_ok h hs' (varPos_sim hs hp ht.1) (varOk_sim ht hs hp hc)
  | var_context => intro st hs hk out hr; cases hr
  | var_stringify_error => intro st hs hk out hr; cases hr
  | unsecure_unresolved => intro st hs hk out hr; cases hr
  | unsecure_ok h hs' => intro st hs hk out hr; cases hr; exact EvalF.unsecure_ok h hs'
  | unsecure_stringify_error => intro st hs hk out hr; cases hr
  | if_unresolved => intro st hs hk out hr; cases hr
  | @if_then stack env st' p t b v r h hth _ ih =>
    intro st hs hk out hr
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨a', ha', _⟩ := analyzeNode_ifN' he'
    exact EvalF.if_then h hth (ih st hs (by simp [OkJ, ha']) out hr)
  | @if_else stack env st' p t b v r h hth _ ih =>
    intro st hs hk out hr
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨a', ha', bb', hbb', _⟩ := analyzeNode_ifN' he'
    exact EvalF.if_else h hth (ih st hs (by simp [OkJ, hbb']) out hr)
  | if_empty h hth => intro st hs hk out hr; cases hr; exact EvalF.if_empty h hth
  | unless_unresolved => intro st hs hk out hr; cases hr
  | unless_skip h hth => intro st hs hk out hr; cases hr; exact EvalF.unless_skip h hth
  | @unless_body stack env st' p body v r h hth _ ih =>
    intro st hs hk out hr
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨a', ha', _⟩ := analyzeNode_unlessN' he'
    exact EvalF.unless_body h hth (ih st hs (by simp [OkJ, ha']) out hr)
  | each_unresolved => intro st hs hk out hr; cases hr
  | each_not_array => intro st hs hk out hr; cases hr
  | @each_items stack env st' p name body items r h _ ih =>
    intro st hs hk out hr
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨a', a1', ha', hj', ha1', hj1', hee⟩ := analyzeNode_eachN' he'
    obtain ⟨e, he2, hse⟩ := analyzeNode_sim ht (.eachN p name body) hs he'
    obtain ⟨_, _, _, _, _, _, hee2⟩ := analyzeNode_eachN' he2
    have hsim : Sim P' P (eachEntry P' st' body) (eachEntry P st body) := by
      rw [hee] at hse; rw [hee2] at hse; exact hse
    exact EvalF.each_items h (ih (eachEntry P st body) hsim (by simp [OkJ, ha1']) out hr)
  | include_cycle => intro st hs hk out hr; cases hr
  | include_missing => intro st hs hk out hr; cases hr
  | include_syntax => intro st hs hk out hr; cases hr
  | include_args_error => intro st hs hk out hr; cases hr
  | include_context => intro st hs hk out hr; cases hr
  | @include_ok stack env st' name args src body bound r hc hl hb hk' ha _ ih =>
    intro st hs hk out hr
    have hk1 : analyzeNodes P' .data body = some .data := by simpa [partialOk] using hk'
    exact EvalF.include_ok hc hl hb (partialOk_tighter ht hk') ha
      (ih .data (show Sim P' P .data .data from rfl) (by simp [OkJ, hk1]) out hr)
  | nodes_nil => intro st hs hk out hr; cases hr; exact EvalF.nodes_nil
  | @nodes_cons_ok stack env st' n ns a b _ _ ih1 ih2 =>
    intro st hs hk out hr
    cases hr
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨m', hm', hrest'⟩ := analyzeNodes_cons he'
    obtain ⟨m, hm, hsm⟩ := analyzeNode_sim ht n hs hm'
    have h1 := ih1 st hs (by simp [OkJ, hm']) a rfl
    have h2 := ih2 m (by rw [afterNode_eq hm']; exact hsm)
      (by rw [afterNode_eq hm']; simp [OkJ, hrest']) b rfl
    rw [← afterNode_eq hm] at h2
    exact EvalF.nodes_cons_ok h1 h2
  | nodes_cons_head_error => intro st hs hk out hr; cases hr
  | nodes_cons_tail_error => intro st hs hk out hr; cases hr
  | each_nil => intro st hs hk out hr; cases hr; exact EvalF.each_nil
  | each_shadow => intro st hs hk out hr; cases hr
  | each_cons_ok hb _ _ ih1 ih2 =>
    intro st hs hk out hr
    cases hr
    exact EvalF.each_cons_ok hb (ih1 st hs (by simpa [OkJ] using hk) _ rfl) (ih2 st hs hk _ rfl)
  | each_cons_head_error => intro st hs hk out hr; cases hr
  | each_cons_tail_error => intro st hs hk out hr; cases hr

/-- 方針を締めて、描画が成功すれば、元の方針でも、同じ出力で成功する。 -/
theorem render_tighter {P' P : Policy} (ht : Tighter P' P) {src : String} {data : Value}
    {ps : List (String × String)} {out : String} (h : render src data ps P' = .ok out) :
    render src data ps P = .ok out := by
  have hspec := (render_iff_I src data ps P' (.ok out)).mp h
  generalize ho : Outcome.ok out = o at hspec
  cases hspec with
  | reject => cases ho
  | context => cases ho
  | bad_data => cases ho
  | run nodes kvs r hl hk hd hv he =>
    cases r with
    | error _ => cases ho
    | ok o' =>
      simp only [toOutcome, Outcome.ok.injEq] at ho
      rw [render_iff_I]
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hk
      obtain ⟨e, he2, _⟩ := analyzeNodes_sim ht nodes (show Sim P' P .data .data from rfl) he'
      have hk' : (analyzeNodes P .data nodes).isSome := by rw [he2]; rfl
      have hev := eval_tighter ht ps (eval_backward he) .data (show Sim P' P .data .data from rfl)
        (by simpa [OkJ] using hk) o' rfl
      have hr : RenderSpec P src data ps (Outcome.ok o') :=
        RenderSpec.run nodes kvs (.ok o') hl hk' hd hv (eval_forward hev)
      simpa [toOutcome] using hr

/-! ### 方針の足し引きは、厳しくする -/

theorem kindLE_refl (k : AttrKind) : kindLE k k = true := by cases k <;> rfl

theorem inNames_sub {l l' : List (List Char)} (h : ∀ a ∈ l, a ∈ l') {x : List Char}
    (hx : inNames l x = true) : inNames l' x = true := by
  simp only [inNames, List.any_eq_true] at hx ⊢
  obtain ⟨a, ha, hb⟩ := hx
  exact ⟨a, h a ha, hb⟩

theorem kindLE_forbid (c u : Bool) :
    kindLE (if c = true then AttrKind.css else if u = true then AttrKind.url else AttrKind.plain)
      (if c = true then AttrKind.forbidden else if u = true then AttrKind.forbiddenUrl else AttrKind.forbidden) = true := by
  cases c <;> cases u <;> rfl

/-- 禁止する属性、禁止する接頭辞、禁止する要素の属性を足し、許すスキームを減らしても、方針は、厳しくなるだけ
（CSS、URL の一覧と、URL と推測する部分は、同じ）。 -/
theorem tighter_of_lists {P' P : Policy} (h1 : ∀ a ∈ P.forbiddenAttrs, a ∈ P'.forbiddenAttrs)
    (h2 : ∀ a ∈ P.forbiddenPrefixes, a ∈ P'.forbiddenPrefixes)
    (h3 : ∀ a ∈ P.forbiddenElemAttrs, a ∈ P'.forbiddenElemAttrs)
    (h4 : P'.cssAttrs = P.cssAttrs) (h5 : P'.urlAttrs = P.urlAttrs) (h6 : P'.urlParts = P.urlParts)
    (h7 : ∀ a ∈ P'.schemes, a ∈ P.schemes) : Tighter P' P := by
  refine ⟨fun e n => ?_, h7⟩
  unfold attrKind
  simp only [h4, h5, h6]
  by_cases hf : (P.forbiddenElemAttrs.any (fun ab => lowerName ab.1 == e && (lowerName ab.2 == n || lowerName ab.2 == compareName n)) ||
      inNames P.forbiddenAttrs n || inNames P.forbiddenAttrs (compareName n) ||
      P.forbiddenPrefixes.any (fun a => (lowerName a).isPrefixOf n || (lowerName a).isPrefixOf (compareName n))) = true
  · have hf' : (P'.forbiddenElemAttrs.any (fun ab => lowerName ab.1 == e && (lowerName ab.2 == n || lowerName ab.2 == compareName n)) ||
        inNames P'.forbiddenAttrs n || inNames P'.forbiddenAttrs (compareName n) ||
        P'.forbiddenPrefixes.any (fun a => (lowerName a).isPrefixOf n || (lowerName a).isPrefixOf (compareName n))) = true := by
      simp only [Bool.or_eq_true, List.any_eq_true] at hf ⊢
      rcases hf with ((hf | hf) | hf) | hf
      · obtain ⟨a, ha, hb⟩ := hf; exact Or.inl (Or.inl (Or.inl ⟨a, h3 a ha, hb⟩))
      · exact Or.inl (Or.inl (Or.inr (inNames_sub h1 hf)))
      · exact Or.inl (Or.inr (inNames_sub h1 hf))
      · obtain ⟨a, ha, hb⟩ := hf; exact Or.inr ⟨a, h2 a ha, hb⟩
    rw [if_pos hf, if_pos hf']
    exact kindLE_refl _
  · rw [if_neg hf]
    by_cases hf' : (P'.forbiddenElemAttrs.any (fun ab => lowerName ab.1 == e && (lowerName ab.2 == n || lowerName ab.2 == compareName n)) ||
        inNames P'.forbiddenAttrs n || inNames P'.forbiddenAttrs (compareName n) ||
        P'.forbiddenPrefixes.any (fun a => (lowerName a).isPrefixOf n || (lowerName a).isPrefixOf (compareName n))) = true
    · rw [if_pos hf']
      exact kindLE_forbid _ _
    · rw [if_neg hf']
      exact kindLE_refl _

end Natsuzora
