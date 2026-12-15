import Natsuzora.ContextSim
import Natsuzora.ContextUrl

/-! 実際の出力に現れる URL 属性の値（§4.7.4）。

出力を、部品（テキストと、エスケープしたデータ）の列として、ブラウザのように読む。URL の属性の値の中では、読んだ文字（データは、
ブラウザが戻した元の文字列）を、値として集める。値が閉じる引用符で終わるとき、その値のスキームは、方針の許すものか、最初の
データより前のテンプレートのテキストだけで決まるものでなければならない。解析（§4.7.1）が決めた状態と、集めた値の対応を
保つことで、出力の全体について、これを示す。 -/

namespace Natsuzora

/-- 出力を読む状態。`st` は、`bFeed` で読んだ状態。`acc` は、URL の属性の値の中なら、そこまでの値。`lead` は、その値の、
最初のデータより前のテンプレートのテキスト。`seen` は、データを読んだか。 -/
structure VS where
  st : Html
  acc : List Char
  lead : List Char
  seen : Bool

/-- テンプレートのテキストの文字 1 つを読む。 -/
def vChar (v : VS) (c : Char) : VS :=
  match v.st with
  | .tag _ _ (.quoted _ q .url _) =>
    if c == quoteChar q then ⟨bStep v.st c, [], [], false⟩
    else ⟨bStep v.st c, v.acc ++ [c], if v.seen then v.lead else v.lead ++ [c], v.seen⟩
  | _ => ⟨bStep v.st c, [], [], false⟩

/-- エスケープしたデータ（元の文字列 `s`）を読む。状態は変わらない（`bFeed_escape`）。URL の値の中なら、値に足す。 -/
def vData (v : VS) (s : String) : VS :=
  match v.st with
  | .tag _ _ (.quoted _ _ .url _) => ⟨v.st, v.acc ++ s.toList, v.lead, true⟩
  | _ => v

/-- 値が、スキームについて安全：スキームは、方針の許すものか、テンプレートのテキスト `lead` だけで決まるもの。 -/
def Gp (acc lead : List Char) : Prop :=
  ∀ sch, browserScheme acc = some sch → schemeOk sch = true ∨ browserScheme lead = some sch

/-- 文字 `c` を読む前の検査：URL の値を閉じる引用符なら、値がスキームについて安全。 -/
def VChecks (v : VS) (c : Char) : Prop :=
  match v.st with
  | .tag _ _ (.quoted _ q .url _) => (c == quoteChar q) = true → Gp v.acc v.lead
  | _ => True

def charsOk : VS → List Char → Prop
  | _, [] => True
  | v, c :: cs => VChecks v c ∧ charsOk (vChar v c) cs

/-- 部品の列を読む。 -/
def vSeg (v : VS) : Seg → VS
  | .text s => s.toList.foldl (vChar) v
  | .esc s => vData v s
  | .raw _ => v

def vRun (v : VS) (segs : List Seg) : VS := segs.foldl (vSeg) v

/-- CSS の値の属性の中に入るデータは、CSS の値の検査（`cssOk`）に通る。 -/
def CssData (st : Html) (s : String) : Prop :=
  match st with
  | .tag _ _ (.quoted _ _ .css _) => cssOk s = true
  | _ => True

/-- 部品の列を読んだとき、データは、変数展開を書ける位置に入り、閉じる URL の値は、どれもスキームについて安全。 -/
def SegsOk (P : Policy) : VS → List Seg → Prop
  | _, [] => True
  | v, .text s :: r => charsOk v s.toList ∧ SegsOk P (s.toList.foldl vChar v) r
  | v, .esc s :: r => varAllowed P v.st = true ∧ CssData v.st s ∧ SegsOk P (vData v s) r
  | _, .raw _ :: _ => False

/-- URL の値の位置 `u` と、集めた値の対応。 -/
def UrlInv : UrlPos → VS → Prop
  | .head p, v => p = urlNorm v.acc ∧ p.find? isUrlStop = none ∧ v.seen = false ∧ v.lead = v.acc
  | .afterData, v => Gp v.acc v.lead
  | .done, v => Gp v.acc v.lead ∧ v.acc.find? isUrlStop ≠ none

/-- 解析の状態 `st` と、出力を読む状態 `v` の対応。 -/
def Rel (st : Html) (v : VS) : Prop :=
  v.st = eraseUrl st ∧
    (match st with
      | .tag _ _ (.quoted _ _ .url u) => UrlInv u v
      | _ => v.acc = [] ∧ v.lead = [] ∧ v.seen = false)

/-! ### 値がスキームについて安全であることの、基本の性質 -/

theorem Gp_of_lead {acc lead : List Char} (h : lead = acc) : Gp acc lead := by
  subst h; intro sch hb; exact Or.inr hb

theorem Gp_append_acc {V L X : List Char} (hV : Gp V L)
    (hX : V.find? isUrlStop = none → X.find? isUrlStop ≠ some ':') : Gp (V ++ X) L := by
  cases hv : V.find? isUrlStop with
  | some x =>
    intro sch hsch
    rw [bs_append_found (by simp [hv]) X] at hsch
    exact hV sch hsch
  | none =>
    intro sch hsch
    have := (bs_find_stop hsch).1
    rw [List.find?_append, hv] at this
    exact absurd (by simpa using this) (hX hv)

theorem Gp_lead_ext {V L : List Char} (h : Gp V L) (X : List Char) : Gp V (L ++ X) := by
  intro sch hb
  rcases h sch hb with h | h
  · exact Or.inl h
  · right
    have := (bs_find_stop h).1
    rw [bs_append_found (by simp [this]) X]
    exact h

theorem UrlInv.gp {u : UrlPos} {v : VS} (h : UrlInv u v) : Gp v.acc v.lead := by
  cases u with
  | head p => exact Gp_of_lead h.2.2.2
  | afterData => exact h
  | done => exact h.1

theorem closeTag_ne_tag (name : List Char) (isEnd : Bool) (e : List Char) (i : Bool) (pos : TagPos) :
    closeTag name isEnd ≠ .tag e i pos := by
  intro h
  unfold closeTag at h
  repeat' split at h
  all_goals simp at h

theorem htmlStep_nontag {st st' : Html} {c : Char}
    (hn : ∀ name isEnd pos, st ≠ .tag name isEnd pos) (h : htmlStep st c = some st') :
    ∀ e i pos, st' = .tag e i pos → pos = .name ∨ pos = .between := by
  intro e i pos he
  subst he
  cases st with
  | data => simp only [htmlStep, Option.some.injEq] at h; repeat' split at h; all_goals simp at h
  | tagOpen =>
    simp only [htmlStep, Option.some.injEq] at h
    repeat' split at h
    all_goals simp at h
    all_goals simp [h]
  | endTagOpen =>
    simp only [htmlStep, Option.some.injEq] at h
    repeat' split at h
    all_goals simp at h
    all_goals simp [h]
  | markup d =>
    cases d <;> (simp only [htmlStep, Option.some.injEq] at h; repeat' split at h; all_goals simp at h)
  | bogus => simp only [htmlStep, Option.some.injEq] at h; repeat' split at h; all_goals simp at h
  | comment k =>
    simp only [htmlStep, Option.some.injEq, commentStep] at h
    repeat' split at h
    all_goals simp at h
  | raw name k =>
    simp only [htmlStep, Option.some.injEq, rawStep] at h
    repeat' split at h
    all_goals simp at h
    all_goals simp [← h]
  | plaintext => simp [htmlStep] at h
  | tag name isEnd pos => exact absurd rfl (hn name isEnd pos)

theorem betweenStep_ne_tagq (name : List Char) (isEnd : Bool) (c : Char) (e : List Char) (i : Bool)
    (n : List Char) (q : Quote) (k : AttrKind) (u : UrlPos) :
    betweenStep name isEnd c ≠ .tag e i (.quoted n q k u) := by
  intro h
  unfold betweenStep at h
  repeat' split at h
  all_goals simp [closeTag_ne_tag] at h
  all_goals exact absurd h (closeTag_ne_tag _ _ _ _ _)

theorem tagStep_url_target {name : List Char} {isEnd : Bool} {pos : TagPos} {c : Char}
    {e : List Char} {i : Bool} {n : List Char} {q : Quote} {u1 : UrlPos}
    (h : tagStep name isEnd pos c = some (.tag e i (.quoted n q .url u1))) :
    (∃ u0, pos = .quoted n q .url u0 ∧ e = name ∧ i = isEnd) ∨ u1 = .head [] := by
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
    all_goals right; exact h.2.2.2.2.2.symm
  | quoted a q' k u =>
    simp only [tagStep] at h
    repeat' split at h
    all_goals simp at h
    all_goals first
      | (obtain ⟨_, _, h1, h2, h3, h4, h5, h6⟩ := h; subst h1 h2 h3 h4 h5; left; exact ⟨u, rfl, rfl, rfl⟩)
      | (exfalso; rename_i hh; apply hh; simp [h.2.2.2.2.1, kindTracks])
  | unquoted =>
    simp only [tagStep] at h
    repeat' split at h
    all_goals simp [closeTag_ne_tag] at h
    all_goals exact absurd h (closeTag_ne_tag _ _ _ _ _)

/-- URL の値の状態に入るのは、URL の値の中からか、値の開始（`.head []`）。 -/
theorem htmlStep_url_target {st : Html} {c : Char} {e : List Char} {i : Bool} {n : List Char}
    {q : Quote} {u1 : UrlPos} (h : htmlStep st c = some (.tag e i (.quoted n q .url u1))) :
    (∃ u0, st = .tag e i (.quoted n q .url u0)) ∨ u1 = .head [] := by
  by_cases hn : ∃ name isEnd pos, st = .tag name isEnd pos
  · obtain ⟨name, isEnd, pos, rfl⟩ := hn
    simp only [htmlStep] at h
    rcases tagStep_url_target h with ⟨u0, rfl, rfl, rfl⟩ | h1
    · exact Or.inl ⟨u0, rfl⟩
    · exact Or.inr h1
  · have hn' : ∀ name isEnd pos, st ≠ .tag name isEnd pos := fun name isEnd pos he => hn ⟨name, isEnd, pos, he⟩
    rcases htmlStep_nontag hn' h e i _ rfl with h1 | h1 <;> cases h1

theorem Rel_eq_st {st : Html} {v : VS} (h : Rel st v) : v.st = eraseUrl st := h.1

theorem Rel_url {e : List Char} {i : Bool} {n : List Char} {q : Quote} {u : UrlPos} {v : VS} :
    Rel (.tag e i (.quoted n q .url u)) v ↔
      (v.st = .tag e i (.quoted n q .url .done) ∧ UrlInv u v) := Iff.rfl

theorem Rel_nonurl {st : Html} {v : VS}
    (h : ¬ ∃ e i n q u, st = .tag e i (.quoted n q .url u)) :
    Rel st v ↔ (v.st = eraseUrl st ∧ v.acc = [] ∧ v.lead = [] ∧ v.seen = false) := by
  unfold Rel
  cases st with
  | tag e i pos =>
    cases pos with
    | quoted n q k u =>
      cases k with
      | url => exact absurd ⟨e, i, n, q, u, rfl⟩ h
      | _ => exact Iff.rfl
    | _ => exact Iff.rfl
  | _ => exact Iff.rfl

theorem eraseUrl_not_urlq {st : Html} (h : ¬ ∃ e i n q u, st = .tag e i (.quoted n q .url u)) :
    ¬ ∃ e i n q u, eraseUrl st = .tag e i (.quoted n q .url u) := by
  rintro ⟨e, i, n, q, u, he⟩
  cases st with
  | tag e' i' pos =>
    cases pos with
    | quoted n' q' k u' =>
      cases k <;> simp [eraseUrl, kindTracks] at he
      all_goals exact h ⟨e', i', n', q', u', by simp_all⟩
    | _ => simp [eraseUrl] at he
  | _ => simp [eraseUrl] at he

theorem Rel_join_quoted {e : List Char} {i : Bool} {n : List Char} {q : Quote} {k : AttrKind}
    {u0 : UrlPos} {v : VS} (ht : kindTracks k = true) (hr : Rel (.tag e i (.quoted n q k u0)) v) :
    Rel (.tag e i (.quoted n q k .afterData)) v := by
  cases k with
  | js => simp [kindTracks] at ht
  | css => simp [kindTracks] at ht
  | url =>
    obtain ⟨h1, h2⟩ := Rel_url.mp hr
    exact Rel_url.mpr ⟨h1, UrlInv.gp h2⟩
  | plain => simp [kindTracks] at ht

theorem Rel_join_left {a b c : Html} {v : VS} (hr : Rel a v) (h : joinHtml a b = some c) :
    Rel c v := by
  unfold joinHtml at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact hr
  · split at h
    · rename_i e i n q k u e' i' n' q' k' u'
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨⟨⟨ht, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hc
        simp only [Option.some.injEq] at h; subst h
        exact Rel_join_quoted ht hr
      · simp at h
    · simp at h

theorem Rel_join_right {a b c : Html} {v : VS} (hr : Rel b v) (h : joinHtml a b = some c) :
    Rel c v := by
  unfold joinHtml at h
  split at h
  · rename_i hab
    simp only [Option.some.injEq] at h; subst h
    have : a = b := by simpa using hab
    subst this; exact hr
  · split at h
    · rename_i e i n q k u e' i' n' q' k' u'
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨⟨⟨ht, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hc
        simp only [Option.some.injEq] at h; subst h
        exact Rel_join_quoted ht hr
      · simp at h
    · simp at h

theorem vChar_nonurl {v : VS} (c : Char)
    (h : ¬ ∃ e i n q u, v.st = .tag e i (.quoted n q .url u)) :
    vChar v c = ⟨bStep v.st c, [], [], false⟩ := by
  unfold vChar
  split
  · rename_i e i n q u hv; exact absurd ⟨e, i, n, q, u, hv⟩ h
  · rfl

theorem VChecks_nonurl {v : VS} (c : Char)
    (h : ¬ ∃ e i n q u, v.st = .tag e i (.quoted n q .url u)) : VChecks v c := by
  unfold VChecks
  split
  · rename_i e i n q u hv; exact absurd ⟨e, i, n, q, u, hv⟩ h
  · trivial

theorem head_step {V p : List Char} {u1 : UrlPos} {c : Char}
    (hp : p = urlNorm V) (hf : p.find? isUrlStop = none) (h : urlStep (.head p) c = some u1) :
    (∃ p', u1 = .head p' ∧ p' = urlNorm (V ++ [c]) ∧ p'.find? isUrlStop = none) ∨
      (u1 = .done ∧ (V ++ [c]).find? isUrlStop ≠ none) := by
  have := foldlM_urlStep_head [c] V p u1 hp hf (by simpa using h)
  simpa using this

theorem after_step {u1 : UrlPos} {c : Char} (h : urlStep .afterData c = some u1) :
    [c].find? isUrlStop ≠ some ':' ∧ (u1 = .afterData ∨ (u1 = .done ∧ [c].find? isUrlStop ≠ none)) :=
  foldlM_urlStep_after [c] u1 (by simpa using h)

theorem find_append_right {V X : List Char} (h : X.find? isUrlStop ≠ none) :
    (V ++ X).find? isUrlStop ≠ none := by
  rw [List.find?_append]
  cases hv : V.find? isUrlStop with
  | some x => simp
  | none => simpa using h

theorem find_append_left {V X : List Char} (h : V.find? isUrlStop ≠ none) :
    (V ++ X).find? isUrlStop ≠ none := by
  rw [List.find?_append]
  cases hv : V.find? isUrlStop with
  | some x => simp
  | none => exact absurd hv h

theorem Gp_ite {V L : List Char} (h : Gp V L) (seen : Bool) (X : List Char) :
    Gp V (if seen then L else L ++ X) := by
  cases seen
  · exact Gp_lead_ext h X
  · exact h

/-- テンプレートのテキストの文字 1 つを読んでも、解析の状態と、出力を読む状態の対応は保たれる。 -/
theorem vChar_rel {st st' : Html} {v : VS} {c : Char} (hr : Rel st v)
    (h : htmlStep st c = some st') : VChecks v c ∧ Rel st' (vChar v c) := by
  by_cases hq : ∃ e i n q u, st = .tag e i (.quoted n q .url u)
  · obtain ⟨e, i, n, q, u, rfl⟩ := hq
    obtain ⟨hvst, hinv⟩ := Rel_url.mp hr
    have h0 := h
    by_cases hc : (c == quoteChar q) = true
    · have hst' : st' = .tag e i .between := by
        simp only [htmlStep, tagStep, hc, ite_true, Option.some.injEq] at h; exact h.symm
      subst hst'
      refine ⟨?_, ?_⟩
      · simp only [VChecks, hvst]; exact fun _ => UrlInv.gp hinv
      · have : vChar v c = ⟨.tag e i .between, [], [], false⟩ := by
          simp [vChar, hvst, hc, bStep, eraseUrl]
        rw [this]
        exact (Rel_nonurl (by simp)).mpr ⟨by simp [eraseUrl, kindTracks], rfl, rfl, rfl⟩
    · have hc' : (c == quoteChar q) = false := by simpa using hc
      simp only [htmlStep_urlValue e i n q u c hc'] at h
      cases hu1 : urlStep u c with
      | none => rw [hu1] at h; simp at h
      | some u1 =>
        rw [hu1] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        have hvc : vChar v c = ⟨bStep v.st c, v.acc ++ [c],
            if v.seen then v.lead else v.lead ++ [c], v.seen⟩ := by
          simp [vChar, hvst, hc']
        have hb : bStep v.st c = .tag e i (.quoted n q .url .done) := by
          rw [hvst]; have := bStep_sim h0; simpa [eraseUrl, kindTracks] using this
        refine ⟨by simp only [VChecks, hvst]; exact fun hh => absurd hh hc, ?_⟩
        rw [hvc]
        refine Rel_url.mpr ⟨hb, ?_⟩
        cases u with
        | head p =>
          obtain ⟨hp, hf, hs, hl⟩ := hinv
          rcases head_step hp hf hu1 with ⟨p', rfl, hp', hf'⟩ | ⟨rfl, hfd⟩
          · refine ⟨hp', hf', hs, ?_⟩
            simp only [hs]; simp [hl]
          · refine ⟨?_, hfd⟩
            simp only [hs]
            exact Gp_of_lead (by simp [hl])
        | afterData =>
          obtain ⟨hne, hst⟩ := after_step hu1
          have hinv' : Gp v.acc v.lead := hinv
          have hg := Gp_ite (Gp_append_acc (X := [c]) hinv' (fun _ => hne)) v.seen [c]
          rcases hst with rfl | ⟨rfl, hfd⟩
          · exact hg
          · exact ⟨hg, find_append_right hfd⟩
        | done =>
          have : u1 = .done := by simpa [urlStep] using hu1.symm
          subst this
          obtain ⟨hg0, hfd⟩ := hinv
          exact ⟨Gp_ite (Gp_append_acc (X := [c]) hg0 (fun hv => absurd hv hfd)) v.seen [c], find_append_left hfd⟩
  · obtain ⟨h1, _⟩ := (Rel_nonurl hq).mp hr
    have hvn : ¬ ∃ e i n q u, v.st = .tag e i (.quoted n q .url u) := by
      rw [h1]; exact eraseUrl_not_urlq hq
    refine ⟨VChecks_nonurl c hvn, ?_⟩
    rw [vChar_nonurl c hvn]
    have hbs : bStep v.st c = eraseUrl st' := by rw [h1]; exact bStep_sim h
    by_cases hq' : ∃ e i n q u, st' = .tag e i (.quoted n q .url u)
    · obtain ⟨e, i, n, q, u1, rfl⟩ := hq'
      rcases htmlStep_url_target h with ⟨u0, hu0⟩ | hu1
      · exact absurd ⟨e, i, n, q, u0, hu0⟩ hq
      · subst hu1
        refine Rel_url.mpr ⟨by simpa [eraseUrl, kindTracks] using hbs, ?_⟩
        exact ⟨by simp [urlNorm, lowerName], rfl, rfl, rfl⟩
    · exact (Rel_nonurl hq').mpr ⟨hbs, rfl, rfl, rfl⟩

theorem charsOk_feed (l : List Char) : ∀ {st st' : Html} {v : VS},
    l.foldlM htmlStep st = some st' → Rel st v →
      charsOk v l ∧ Rel st' (l.foldl (vChar) v) := by
  induction l with
  | nil => intro st st' v h hr; simp at h; subst h; exact ⟨trivial, hr⟩
  | cons c l ih =>
    intro st st' v h hr
    simp only [List.foldlM_cons] at h
    cases h1 : htmlStep st c with
    | none => simp [h1] at h
    | some s1 =>
      simp only [h1, Option.bind_some] at h
      obtain ⟨hchk, hrel⟩ := vChar_rel hr h1
      obtain ⟨h2, h3⟩ := ih h hrel
      exact ⟨⟨hchk, h2⟩, by simpa using h3⟩

theorem vData_nonurl {v : VS} (s : String) (h : ¬ ∃ e i n q u, v.st = .tag e i (.quoted n q .url u)) :
    vData v s = v := by
  unfold vData
  split
  · rename_i e i n q u hv; exact absurd ⟨e, i, n, q, u, hv⟩ h
  · rfl

/-- データを読んでも、解析の状態と、出力を読む状態の対応は保たれる。 -/
theorem vData_rel {st : Html} {v : VS} {s : String} (hr : Rel st v)
    (hc : varOk st s = true) : Rel (varNext st) (vData v s) := by
  by_cases hq : ∃ e i n q u, st = .tag e i (.quoted n q .url u)
  · obtain ⟨e, i, n, q, u, rfl⟩ := hq
    obtain ⟨hvst, hinv⟩ := Rel_url.mp hr
    have hvd : vData v s = ⟨v.st, v.acc ++ s.toList, v.lead, true⟩ := by simp [vData, hvst]
    rw [hvd]
    cases u with
    | head p =>
      simp only [varNext]
      refine Rel_url.mpr ⟨hvst, ?_⟩
      have hok : urlOk (some p) s = true := hc
      exact fun sch hb => Or.inl (head_data hinv.1 hok sch hb)
    | afterData =>
      simp only [varNext]
      refine Rel_url.mpr ⟨hvst, ?_⟩
      have hok : urlOk none s = true := hc
      have hinv' : Gp v.acc v.lead := hinv
      exact Gp_append_acc hinv' (fun _ => urlOk_none_find hok)
    | done =>
      simp only [varNext]
      refine Rel_url.mpr ⟨hvst, ?_⟩
      obtain ⟨hg0, hfd⟩ := hinv
      exact ⟨Gp_append_acc hg0 (fun hv => absurd hv hfd), find_append_left hfd⟩
  · obtain ⟨h1, _⟩ := (Rel_nonurl hq).mp hr
    have hvn : ¬ ∃ e i n q u, v.st = .tag e i (.quoted n q .url u) := by
      rw [h1]; exact eraseUrl_not_urlq hq
    rw [vData_nonurl s hvn]
    have : varNext st = st := by
      cases st with
      | tag e i pos =>
        cases pos with
        | quoted n q k u =>
          cases k with
          | url => exact absurd ⟨e, i, n, q, u, rfl⟩ hq
          | _ => rfl
        | _ => rfl
      | _ => rfl
    rw [this]; exact hr

theorem extraForbidden_eraseUrl (P : Policy) (st : Html) : extraForbidden P (eraseUrl st) = extraForbidden P st := by
  cases st with
  | tag e i pos =>
    cases pos with
    | quoted n q k u => cases k <;> simp [eraseUrl, kindTracks, extraForbidden]
    | _ => rfl
  | _ => rfl

theorem jsBlocked_eraseUrl (P : Policy) (st : Html) : jsBlocked P (eraseUrl st) = jsBlocked P st := by
  cases st with
  | tag e i pos =>
    cases pos with
    | quoted n q k u => cases k <;> simp [eraseUrl, kindTracks, jsBlocked]
    | _ => rfl
  | _ => rfl

theorem varAllowed_eraseUrl {P : Policy} (st : Html) : varAllowed P (eraseUrl st) = varAllowed P st := by
  simp [varAllowed, varPos_eraseUrl, extraForbidden_eraseUrl, jsBlocked_eraseUrl]

theorem cssData_of_varOk {st : Html} {s : String} (h : varOk st s = true) :
    CssData (eraseUrl st) s := by
  cases st with
  | tag e i pos =>
    cases pos with
    | quoted n q k u =>
      cases k <;> simp [eraseUrl, kindTracks, CssData] at h ⊢
      simpa [varOk] using h
    | _ => simp [eraseUrl, CssData]
  | _ => simp [eraseUrl, CssData]

theorem SegsOk_append {P : Policy} : ∀ {s1 s2 : List Seg} {v : VS}, SegsOk P v s1 →
    SegsOk P (vRun v s1) s2 → SegsOk P v (s1 ++ s2) := by
  intro s1
  induction s1 with
  | nil => intro s2 v _ h2; simpa [vRun] using h2
  | cons seg rest ih =>
    intro s2 v h1 h2
    cases seg with
    | text t =>
      simp only [SegsOk] at h1
      refine ⟨h1.1, ih h1.2 ?_⟩
      simpa [vRun, vSeg] using h2
    | esc t =>
      simp only [SegsOk] at h1
      refine ⟨h1.1, h1.2.1, ih h1.2.2 ?_⟩
      simpa [vRun, vSeg] using h2
    | raw t => exact absurd h1 (by simp [SegsOk])

theorem vRun_append (v : VS) (s1 s2 : List Seg) :
    vRun v (s1 ++ s2) = vRun (vRun v s1) s2 := by
  simp [vRun, List.foldl_append]

/-! ### 解析の結果の分解（合わせ方を含む） -/

theorem analyzeNode_ifN' {P : Policy} {st e : Html} {p : Path} {t : List Node} {b : Option (List Node)}
    (h : analyzeNode P st (.ifN p t b) = some e) :
    ∃ a, analyzeNodes P st t = some a ∧
      (match b with
        | none => joinHtml a st = some e
        | some bl => ∃ bb, analyzeNodes P st bl = some bb ∧ joinHtml a bb = some e) := by
  cases b with
  | none =>
    simp only [analyzeNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, a', hst, h⟩ := h
    obtain rfl := Option.some.inj hst
    exact ⟨a, ha, h⟩
  | some bl =>
    simp only [analyzeNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, bb, hb, h⟩ := h
    exact ⟨a, ha, bb, hb, h⟩

theorem analyzeNode_unlessN' {P : Policy} {st e : Html} {p : Path} {body : List Node}
    (h : analyzeNode P st (.unlessN p body) = some e) :
    ∃ a, analyzeNodes P st body = some a ∧ joinHtml a st = some e := by
  simp only [analyzeNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, h⟩

theorem analyzeNode_eachN' {P : Policy} {st e : Html} {p : Path} {name : String} {body : List Node}
    (h : analyzeNode P st (.eachN p name body) = some e) :
    ∃ a a1, analyzeNodes P st body = some a ∧ joinHtml st a = some (eachEntry P st body) ∧
      analyzeNodes P (eachEntry P st body) body = some a1 ∧
      joinHtml (eachEntry P st body) a1 = some (eachEntry P st body) ∧ e = eachEntry P st body := by
  simp only [analyzeNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, s1, hs1, a1, ha1, s2, hs2, hite⟩ := h
  have hen : eachEntry P st body = s1 := by simp [eachEntry, ha, hs1]
  split at hite
  · rename_i hs
    simp only [Option.some.injEq] at hite
    subst hite
    have hs' : s2 = s1 := by simpa using hs
    subst hs'
    rw [hen]
    exact ⟨a, a1, ha, hs1, ha1, hs2, rfl⟩
  · simp at hite

/-- 評価の対象 `j` を状態 `st` から読んだ解析の結果。`each` の反復は、`st` に戻る。 -/
def EndsV (P : Policy) (st : Html) : Judge → Html → Prop
  | .node n, e => analyzeNode P st n = some e
  | .nodes ns, e => analyzeNodes P st ns = some e
  | .each _ body _, e => (∃ a1, analyzeNodes P st body = some a1 ∧ joinHtml st a1 = some st) ∧ e = st

/-- 出力の全体について：`unsecure` を使わないとき、部品の列を、解析の状態と対応する状態から読むと、データは、変数展開を
書ける位置に入り、閉じる URL の値は、どれもスキームについて安全で、終わりの状態は、解析の終わりの状態に対応する。 -/
theorem output_values (ps : List (String × String)) (hps : PartialsSafe ps)
    {stack : List String} {env : Env} {st : Html} {j : Judge} {r : Except Error String}
    (h : EvalF P ps stack env st j r) :
    ∀ e, EndsV P st j e → JSafe j → ∀ v, Rel st v → ∀ out, r = .ok out →
      ∃ segs : List Seg, out = String.join (segs.map Seg.out) ∧
        (∀ seg ∈ segs, (∃ s, seg = .text s) ∨ ∃ s, seg = .esc s) ∧
        SegsOk P v segs ∧ Rel e (vRun v segs) := by
  induction h with
  | @text _ _ st s =>
    intro e he _ v hv out hr
    cases hr
    have hf := analyzeNode_text (show analyzeNode P st (.text s) = some e from he)
    obtain ⟨h1, h2⟩ := charsOk_feed s.toList (show s.toList.foldlM htmlStep st = some e from hf) hv
    exact ⟨[.text s], by simp [Seg.out], by simp, by simp [SegsOk, h1], by simpa [vRun, vSeg] using h2⟩
  | var_unresolved => intro e he hj v hv out hr; cases hr
  | @var_ok _ _ st _ _ _ s _ _ hp hc =>
    intro e he _ v hv out hr
    cases hr
    obtain ⟨hvp, rfl⟩ := analyzeNode_var (show analyzeNode P st (.var _ _) = some e from he)
    refine ⟨[.esc s], by simp [Seg.out], by simp, ?_, ?_⟩
    · simp only [SegsOk, and_true]
      rw [(Rel_eq_st hv)]; exact ⟨(varAllowed_eraseUrl st).trans hvp, cssData_of_varOk hc⟩
    · simpa [vRun, vSeg] using vData_rel hv hc
  | var_context => intro e he hj v hv out hr; cases hr
  | var_stringify_error => intro e he hj v hv out hr; cases hr
  | unsecure_unresolved => intro e he hj v hv out hr; cases hr
  | unsecure_ok => intro e he hj v hv out hr; simp [JSafe, NoUnsecureNode] at hj
  | unsecure_stringify_error => intro e he hj v hv out hr; cases hr
  | if_unresolved => intro e he hj v hv out hr; cases hr
  | @if_then stack env st p t b v r hres ht _ ih =>
    intro e he hj w hw out hr
    obtain ⟨a, ha, hb⟩ := analyzeNode_ifN' (show analyzeNode P st (.ifN p t b) = some e from he)
    obtain ⟨segs, ho, hs, hk, hrel⟩ := ih a ha
      (by simp only [JSafe, NoUnsecureNode] at hj ⊢; exact hj.1) w hw out hr
    refine ⟨segs, ho, hs, hk, ?_⟩
    cases b with
    | none => exact Rel_join_left hrel hb
    | some bl => obtain ⟨bb, _, hjn⟩ := hb; exact Rel_join_left hrel hjn
  | @if_else stack env st p t b' v r hres ht _ ih =>
    intro e he hj w hw out hr
    obtain ⟨a, ha, bb, hbb, hjn⟩ := analyzeNode_ifN' (show analyzeNode P st (.ifN p t (some b')) = some e from he)
    obtain ⟨segs, ho, hs, hk, hrel⟩ := ih bb hbb
      (by simp only [JSafe, NoUnsecureNode, NoUnsecureOpt] at hj ⊢; exact hj.2) w hw out hr
    exact ⟨segs, ho, hs, hk, Rel_join_right hrel hjn⟩
  | @if_empty stack env st p t v hres ht =>
    intro e he hj w hw out hr
    cases hr
    obtain ⟨a, ha, hjn⟩ := analyzeNode_ifN' (show analyzeNode P st (.ifN p t none) = some e from he)
    exact ⟨[], by simp, by simp, by simp [SegsOk], by simpa [vRun] using Rel_join_right hw hjn⟩
  | unless_unresolved => intro e he hj v hv out hr; cases hr
  | @unless_skip stack env st p body v hres ht =>
    intro e he hj w hw out hr
    cases hr
    obtain ⟨a, ha, hjn⟩ := analyzeNode_unlessN' (show analyzeNode P st (.unlessN p body) = some e from he)
    exact ⟨[], by simp, by simp, by simp [SegsOk], by simpa [vRun] using Rel_join_right hw hjn⟩
  | @unless_body stack env st p body v r hres ht _ ih =>
    intro e he hj w hw out hr
    obtain ⟨a, ha, hjn⟩ := analyzeNode_unlessN' (show analyzeNode P st (.unlessN p body) = some e from he)
    obtain ⟨segs, ho, hs, hk, hrel⟩ := ih a ha (by simpa [JSafe, NoUnsecureNode] using hj) w hw out hr
    exact ⟨segs, ho, hs, hk, Rel_join_left hrel hjn⟩
  | each_unresolved => intro e he hj v hv out hr; cases hr
  | each_not_array => intro e he hj v hv out hr; cases hr
  | @each_items stack env st p name body items r hres _ ih =>
    intro e he hj w hw out hr
    obtain ⟨a, a1, ha, hja, ha1, hja1, hee⟩ :=
      analyzeNode_eachN' (show analyzeNode P st (.eachN p name body) = some e from he)
    have hw1 : Rel (eachEntry P st body) w := Rel_join_left hw hja
    obtain ⟨segs, ho, hs, hk, hrel⟩ := ih (eachEntry P st body) ⟨⟨a1, ha1, hja1⟩, rfl⟩
      (by simpa [JSafe, NoUnsecureNode] using hj) w hw1 out hr
    exact ⟨segs, ho, hs, hk, by rw [hee]; exact hrel⟩
  | include_cycle => intro e he hj v hv out hr; cases hr
  | include_missing => intro e he hj v hv out hr; cases hr
  | include_syntax => intro e he hj v hv out hr; cases hr
  | include_args_error => intro e he hj v hv out hr; cases hr
  | include_context => intro e he hj v hv out hr; cases hr
  | @include_ok stack env st name args src body bound r hc hl hb hk ha hr' ih =>
    intro e he hj w hw out hr
    obtain ⟨rfl, rfl⟩ := analyzeNode_includeN (show analyzeNode P st (.includeN name args) = some e from he)
    have hk' : analyzeNodes P .data body = some .data := by simpa [partialOk] using hk
    have hsafe : JSafe (.nodes body) := by
      simpa [JSafe] using hps name src body (lookup_mem_pair ps name src hl) hb
    exact ih .data hk' hsafe w hw out hr
  | @nodes_nil stack env st =>
    intro e he _ w hw out hr
    cases hr
    have : st = e := by simpa [EndsV, analyzeNodes] using he
    subst this
    exact ⟨[], by simp, by simp, by simp [SegsOk], by simpa [vRun] using hw⟩
  | @nodes_cons_ok stack env st n ns a b _ _ ih1 ih2 =>
    intro e he hj w hw out hr
    cases hr
    obtain ⟨m, hm, hrest⟩ := analyzeNodes_cons (show analyzeNodes P st (n :: ns) = some e from he)
    have hj' : JSafe (.node n) ∧ JSafe (.nodes ns) := by simpa only [JSafe, NoUnsecureNodes] using hj
    obtain ⟨s1, o1, t1, k1, r1⟩ := ih1 m hm hj'.1 w hw a rfl
    rw [afterNode_eq hm] at ih2
    obtain ⟨s2, o2, t2, k2, r2⟩ := ih2 e hrest hj'.2 (vRun w s1) r1 b rfl
    refine ⟨s1 ++ s2, by rw [join_segs_append, ← o1, ← o2], ?_, SegsOk_append k1 k2, ?_⟩
    · intro seg hseg
      rcases List.mem_append.mp hseg with hs | hs
      · exact t1 seg hs
      · exact t2 seg hs
    · rw [vRun_append]; exact r2
  | nodes_cons_head_error => intro e he hj v hv out hr; cases hr
  | nodes_cons_tail_error => intro e he hj v hv out hr; cases hr
  | @each_nil stack env st name body =>
    intro e he _ w hw out hr
    cases hr
    exact ⟨[], by simp, by simp, by simp [SegsOk], by simpa [vRun, he.2] using hw⟩
  | each_shadow => intro e he hj v hv out hr; cases hr
  | @each_cons_ok stack env st name body it its a b hb _ _ ih1 ih2 =>
    intro e he hj w hw out hr
    cases hr
    obtain ⟨⟨a1, ha1, hja1⟩, hee⟩ := he
    have hj' : JSafe (.nodes body) := by simpa [JSafe] using hj
    obtain ⟨s1, o1, t1, k1, r1⟩ := ih1 a1 ha1 hj' w hw a rfl
    have r1' : Rel st (vRun w s1) := Rel_join_right r1 hja1
    obtain ⟨s2, o2, t2, k2, r2⟩ := ih2 e ⟨⟨a1, ha1, hja1⟩, hee⟩ hj (vRun w s1) r1' b rfl
    refine ⟨s1 ++ s2, by rw [join_segs_append, ← o1, ← o2], ?_, SegsOk_append k1 k2, ?_⟩
    · intro seg hseg
      rcases List.mem_append.mp hseg with hs | hs
      · exact t1 seg hs
      · exact t2 seg hs
    · rw [vRun_append]; exact r2
  | each_cons_head_error => intro e he hj v hv out hr; cases hr
  | each_cons_tail_error => intro e he hj v hv out hr; cases hr

/-- 出力を読み始める状態：テキストの中。 -/
def VS.start : VS := ⟨.data, [], [], false⟩

/-- `render` が成功したとき（`unsecure` を使わないテンプレート）、出力は、テキストとエスケープしたデータの部品の連結で、
先頭から読むと、データは、どれも、変数展開を書ける位置に入り、閉じる URL の値は、どれも、ブラウザが取り出すスキームが、
方針の許すものか、その値の最初のデータより前のテンプレートのテキストだけで決まるものである。 -/
theorem renderOutputSafe {src : String} {data : Value} {ps : List (String × String)} {out : String}
    (hps : PartialsSafe ps) (hj : ∀ nodes, Loads src nodes → NoUnsecureNodes nodes)
    (h : render src data ps P = .ok out) :
    ∃ segs : List Seg, out = String.join (segs.map Seg.out) ∧
      (∀ seg ∈ segs, (∃ s, seg = .text s) ∨ ∃ s, seg = .esc s) ∧ SegsOk P VS.start segs := by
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
      obtain ⟨segs, ho2, ht, hs, _⟩ := output_values ps hps (eval_backward he) e he'
        (by simpa [JSafe] using hj nodes hl) VS.start ⟨rfl, rfl, rfl, rfl⟩ o' rfl
      exact ⟨segs, ho ▸ ho2, ht, hs⟩

end Natsuzora
