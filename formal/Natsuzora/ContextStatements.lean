import Natsuzora.ContextValue

/-! 出力の安全性の主張（`Theorems.lean` の `render_output_safe`）に使う、読みやすい定義と、その証明。

出力を、部品（テキストと、エスケープしたデータ）の列として、先頭から `bStep`（§4.7.2 の状態機械）で読む。
- `dataSpots segs`：データの部品ごとに、その直前まで読んだ状態と、データ（エスケープする前）の組。
- `styleData segs`：`style` 属性の値の中に入ったデータ。
- `urlRuns segs`：閉じる引用符で終わった URL の属性の値ごとに、値を、テンプレートのテキストとデータ（元の文字列）の
  列（`UPiece`）として。値の文字列は `flat`、最初のデータより前のテンプレートのテキストは `leadText`（`ContextUrl.lean`）。 -/

namespace Natsuzora

/-- データの部品ごとに、出力を先頭からその直前まで読んだ状態（`bFeed`）と、データの組。 -/
def dataSpotsP : Html → List Seg → List (Html × String)
  | _, [] => []
  | b, seg :: r =>
    (match seg with
      | .esc s => [(b, s)]
      | _ => []) ++ dataSpotsP (bFeed b seg.out) r

/-- データの位置の一覧。 -/
def dataSpots (segs : List Seg) : List (Html × String) := dataSpotsP .data segs

/-- `style` 属性の、引用符で囲んだ値の中に入ったデータ。 -/
def styleData (segs : List Seg) : List String :=
  (dataSpots segs).filterMap fun p =>
    match p.1 with
    | .tag _ _ (.quoted _ _ .css _) => some p.2
    | _ => none

/-- 状態が、URL の属性の、引用符で囲んだ値の中か。 -/
def inUrlValue : Html → Bool
  | .tag _ _ (.quoted _ _ .url _) => true
  | _ => false

/-- テンプレートのテキストを 1 文字ずつ（`bStep`）読み、URL の属性の値を集める。`cur` は、読みかけの値（テキストの文字と
データの列）。値を閉じる引用符を読むと、`cur` を閉じた値として返す。返すのは、閉じた値の一覧、読んだあとの状態、
読みかけの値。 -/
def runChars : Html → List UPiece → List Char → List (List UPiece) × Html × List UPiece
  | st, cur, [] => ([], st, cur)
  | st, cur, c :: cs =>
    match st with
    | .tag _ _ (.quoted _ q .url _) =>
      if c == quoteChar q then
        let r := runChars (bStep st c) [] cs
        (cur :: r.1, r.2)
      else runChars (bStep st c) (cur ++ [.txt (String.singleton c)]) cs
    | _ => runChars (bStep st c) [] cs

/-- 出力の部品の列を先頭から読み、閉じた URL の属性の値を集める。データの部品は、URL の値の中なら、元の文字列として
値に足す（ブラウザは、エスケープした文字参照を戻して読む）。 -/
def urlRunsP : Html → List UPiece → List Seg → List (List UPiece)
  | _, _, [] => []
  | st, cur, .text s :: r =>
    let x := runChars st cur s.toList
    x.1 ++ urlRunsP x.2.1 x.2.2 r
  | st, cur, .esc s :: r =>
    urlRunsP (bFeed st (escape s)) (if inUrlValue st then cur ++ [.dat s] else []) r
  | st, cur, .raw s :: r =>
    let x := runChars st cur s.toList
    x.1 ++ urlRunsP x.2.1 x.2.2 r

/-- 閉じた URL の属性の値の一覧。値 `r` の文字列は `flat r`、最初のデータより前のテンプレートのテキストは `leadText r`。 -/
def urlRuns (segs : List Seg) : List (List UPiece) := urlRunsP .data [] segs

/-! ### 読む状態の性質 -/

/-- 引用符で囲んだ値の状態の分類は、要素名と属性名から決めたもの（`attrKind`）。 -/
def KindOk (st : Html) : Prop :=
  ∀ e i n q k u, st = .tag e i (.quoted n q k u) → k = attrKind e n

theorem vChar_st (v : VS) (c : Char) : (vChar v c).st = bStep v.st c := by
  unfold vChar; split
  · split <;> rfl
  · rfl

theorem foldl_vChar_st (l : List Char) : ∀ (v : VS),
    (l.foldl (vChar) v).st = l.foldl bStep v.st := by
  induction l with
  | nil => intro v; rfl
  | cons c l ih => intro v; simp only [List.foldl_cons]; rw [ih, vChar_st]

theorem vData_st (v : VS) (s : String) : (vData v s).st = v.st := by
  unfold vData; split <;> rfl

theorem bStep_erased (x : Html) (c : Char) : eraseUrl (bStep x c) = bStep x c := by
  unfold bStep; exact eraseUrl_idem _

theorem foldl_bStep_erased (l : List Char) : ∀ (x : Html), eraseUrl x = x →
    eraseUrl (l.foldl bStep x) = l.foldl bStep x := by
  induction l with
  | nil => intro x h; exact h
  | cons c l ih => intro x _; exact ih _ (bStep_erased x c)

theorem KindOk_erase {x : Html} (h : KindOk x) : KindOk (eraseUrl x) := by
  intro e i n q k u he
  cases x with
  | tag e' i' pos =>
    cases pos with
    | quoted n' q' k' u' =>
      have h2 : eraseUrl (.tag e' i' (.quoted n' q' k' u')) =
          .tag e' i' (.quoted n' q' k' (if kindTracks k' then .done else u')) := by
        simp only [eraseUrl]; split <;> rfl
      rw [h2] at he
      simp only [Html.tag.injEq, TagPos.quoted.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := he
      exact h _ _ _ _ _ _ rfl
    | _ => simp [eraseUrl] at he
  | _ => simp [eraseUrl] at he

theorem KindOk_nonquoted {x : Html} (h : ¬ ∃ e i n q k u, x = .tag e i (.quoted n q k u)) :
    KindOk x := fun e i n q k u he => absurd ⟨e, i, n, q, k, u, he⟩ h

theorem tagStep_quoted_source {name : List Char} {isEnd : Bool} {pos : TagPos} {c : Char}
    {e : List Char} {i : Bool} {n : List Char} {q : Quote} {k : AttrKind} {u : UrlPos}
    (h : tagStep name isEnd pos c = some (.tag e i (.quoted n q k u))) :
    (∃ u0, pos = .quoted n q k u0 ∧ e = name ∧ i = isEnd) ∨
      (pos = .beforeValue n ∧ k = attrKind name n ∧ u = .head [] ∧ e = name ∧ i = isEnd) := by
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

theorem KindOk_htmlStep {x y : Html} {c : Char} (hx : KindOk x)
    (hq : ¬ ∃ e i n q k u, x = .tag e i (.quoted n q k u)) (h : htmlStep x c = some y) :
    KindOk y := by
  intro e i n q k u hy
  subst hy
  by_cases ht : ∃ name isEnd pos, x = .tag name isEnd pos
  · obtain ⟨name, isEnd, pos, rfl⟩ := ht
    simp only [htmlStep] at h
    rcases tagStep_quoted_source h with ⟨u0, rfl, _, _⟩ | ⟨_, hk, _, rfl, _⟩
    · exact absurd ⟨name, isEnd, n, q, k, u0, rfl⟩ hq
    · exact hk
  · have hn : ∀ name isEnd pos, x ≠ .tag name isEnd pos := fun a b c h' => ht ⟨a, b, c, h'⟩
    rcases htmlStep_nontag hn h e i _ rfl with h1 | h1 <;> cases h1

theorem KindOk_bStep {x : Html} (hx : KindOk x) (c : Char) : KindOk (bStep x c) := by
  unfold bStep
  apply KindOk_erase
  split
  · split
    · exact KindOk_nonquoted (by simp)
    · exact hx
  · rename_i hne
    have hq : ¬ ∃ e i n q k u, x = .tag e i (.quoted n q k u) := by
      rintro ⟨e, i, n, q, k, u, rfl⟩; exact hne _ _ _ _ _ _ rfl
    cases h : htmlStep x c with
    | none => exact hx
    | some y => exact KindOk_htmlStep hx hq h

theorem KindOk_foldl (l : List Char) : ∀ {x : Html}, KindOk x → KindOk (l.foldl bStep x) := by
  induction l with
  | nil => intro x h; exact h
  | cons c l ih => intro x h; exact ih (KindOk_bStep h c)

/-! ### 部品の列を読んだ結果から、読みやすい主張へ -/

theorem bFeed_escape' {x : Html} (he : eraseUrl x = x) (hv : varPos x = true) (s : String) :
    bFeed x (escape s) = x := by
  have := bFeed_escape (st := x) hv s
  rwa [he] at this

/-- 部品の列を読んだ結果（`SegsOk`）から、データの位置と、CSS の値のデータについての主張を取り出す。 -/
theorem segsOk_spots {P : Policy} (segs : List Seg) : ∀ {v : VS}, eraseUrl v.st = v.st → KindOk v.st →
    SegsOk P v segs →
      ∀ p ∈ dataSpotsP v.st segs, varAllowed P p.1 = true ∧ CssData p.1 p.2 ∧ KindOk p.1 := by
  induction segs with
  | nil => intro v _ _ _; simp [dataSpotsP]
  | cons seg r ih =>
    intro v he hk h
    cases seg with
    | text s =>
      simp only [SegsOk] at h
      have hst : (s.toList.foldl (vChar) v).st = bFeed v.st s := by
        rw [foldl_vChar_st]; rfl
      have he' : eraseUrl (s.toList.foldl (vChar) v).st = (s.toList.foldl (vChar) v).st := by
        rw [foldl_vChar_st]; exact foldl_bStep_erased _ _ he
      have hk' : KindOk (s.toList.foldl (vChar) v).st := by
        rw [foldl_vChar_st]; exact KindOk_foldl _ hk
      have h1 := ih he' hk' h.2
      rw [hst] at h1
      intro p hp
      simp only [dataSpotsP, Seg.out, List.nil_append] at hp
      exact h1 p hp
    | esc s =>
      simp only [SegsOk] at h
      obtain ⟨hv, hc, h'⟩ := h
      have he' : eraseUrl (vData v s).st = (vData v s).st := by rw [vData_st]; exact he
      have hk' : KindOk (vData v s).st := by rw [vData_st]; exact hk
      have h1 := ih he' hk' h'
      rw [vData_st] at h1
      intro p hp
      simp only [dataSpotsP, Seg.out, List.singleton_append, List.mem_cons] at hp
      rw [bFeed_escape' he (varPos_of_allowed hv)] at hp
      rcases hp with rfl | hp
      · exact ⟨hv, hc, hk⟩
      · exact h1 p hp
    | raw s => simp [SegsOk] at h

/-! ### 集めた URL の値と、内部の読み方の対応 -/

/-- 値にデータがあるか。 -/
def hasDat (cur : List UPiece) : Bool :=
  cur.any fun p => match p with
    | .dat _ => true
    | .txt _ => false

theorem flat_append (a b : List UPiece) : flat (a ++ b) = flat a ++ flat b := by
  simp [flat, List.flatMap_append]

theorem leadText_txt (t : String) : ∀ cur : List UPiece,
    leadText (cur ++ [.txt t]) = if hasDat cur then leadText cur else leadText cur ++ t.toList := by
  intro cur
  induction cur with
  | nil => simp [leadText, hasDat]
  | cons p r ih =>
    cases p with
    | txt s =>
      have hd : hasDat (.txt s :: r) = hasDat r := by simp [hasDat]
      simp only [List.cons_append, leadText, ih, hd]
      cases hasDat r <;> simp
    | dat s => simp [leadText, hasDat]

theorem leadText_dat (d : String) : ∀ cur : List UPiece, leadText (cur ++ [.dat d]) = leadText cur := by
  intro cur
  induction cur with
  | nil => simp [leadText]
  | cons p r ih =>
    cases p with
    | txt s => simp only [List.cons_append, leadText, ih]
    | dat s => simp [leadText]

theorem hasDat_txt (t : String) (cur : List UPiece) : hasDat (cur ++ [.txt t]) = hasDat cur := by
  simp [hasDat]

theorem hasDat_dat (d : String) (cur : List UPiece) : hasDat (cur ++ [.dat d]) = true := by
  simp [hasDat]

/-- 内部の読み方の状態 `v` と、読みかけの値 `cur` の対応：URL の値の中では、集めた値、最初のデータより前のテキスト、
データを読んだかが、一致する。 -/
def RunInv (v : VS) (st : Html) (cur : List UPiece) : Prop :=
  v.st = st ∧ (inUrlValue st = true → v.acc = flat cur ∧ v.lead = leadText cur ∧ v.seen = hasDat cur)

theorem inUrlValue_iff {st : Html} :
    inUrlValue st = true ↔ ∃ e i n q u, st = .tag e i (.quoted n q .url u) := by
  constructor
  · intro h
    unfold inUrlValue at h
    split at h
    · rename_i e i n q u; exact ⟨e, i, n, q, u, rfl⟩
    · simp at h
  · rintro ⟨e, i, n, q, u, rfl⟩; rfl

theorem vData_url {v : VS} {s : String} (h : inUrlValue v.st = true) :
    vData v s = ⟨v.st, v.acc ++ s.toList, v.lead, true⟩ := by
  obtain ⟨e, i, n, q, u, hv⟩ := inUrlValue_iff.mp h
  simp [vData, hv]

theorem vChar_url {v : VS} {c : Char} {e : List Char} {i : Bool} {n : List Char} {q : Quote}
    {u : UrlPos} (hv : v.st = .tag e i (.quoted n q .url u)) :
    vChar v c = if c == quoteChar q then ⟨bStep v.st c, [], [], false⟩
      else ⟨bStep v.st c, v.acc ++ [c], if v.seen then v.lead else v.lead ++ [c], v.seen⟩ := by
  unfold vChar; rw [hv]

theorem runChars_ok (cs : List Char) : ∀ {v : VS} {st : Html} {cur : List UPiece},
    RunInv v st cur → charsOk v cs →
      (∀ r ∈ (runChars st cur cs).1, Gp (flat r) (leadText r)) ∧
      RunInv (cs.foldl (vChar) v) (runChars st cur cs).2.1 (runChars st cur cs).2.2 := by
  induction cs with
  | nil => intro v st cur hi _; exact ⟨by simp [runChars], hi⟩
  | cons c cs ih =>
    intro v st cur hi h
    obtain ⟨hst, hinv⟩ := hi
    simp only [charsOk] at h
    by_cases hq : ∃ e i n q u, st = .tag e i (.quoted n q .url u)
    · obtain ⟨e, i, n, q, u, rfl⟩ := hq
      obtain ⟨hacc, hlead, hseen⟩ := hinv rfl
      have hchk := h.1
      simp only [VChecks, hst] at hchk
      by_cases hc : (c == quoteChar q) = true
      · have hv' : vChar v c = ⟨bStep v.st c, [], [], false⟩ := by rw [vChar_url hst, if_pos hc]
        have hi' : RunInv (vChar v c) (bStep (.tag e i (.quoted n q .url u)) c) [] := by
          rw [hv', hst]; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
        obtain ⟨h1, h2⟩ := ih hi' h.2
        refine ⟨?_, by simpa [runChars, hc] using h2⟩
        intro r hr
        simp only [runChars, hc, ite_true, List.mem_cons] at hr
        rcases hr with rfl | hr
        · rw [← hacc, ← hlead]; exact hchk hc
        · exact h1 r hr
      · have hc' : (c == quoteChar q) = false := by simpa using hc
        have hv' : vChar v c = ⟨bStep v.st c, v.acc ++ [c], if v.seen then v.lead else v.lead ++ [c], v.seen⟩ := by
          rw [vChar_url hst, if_neg hc]
        have hi' : RunInv (vChar v c) (bStep (.tag e i (.quoted n q .url u)) c)
            (cur ++ [.txt (String.singleton c)]) := by
          rw [hv', hst]
          refine ⟨rfl, fun _ => ⟨?_, ?_, ?_⟩⟩
          · simp [flat_append, hacc, flat, UPiece.chars]
          · rw [leadText_txt, hlead, hseen]; cases hasDat cur <;> simp
          · rw [hasDat_txt, hseen]
        obtain ⟨h1, h2⟩ := ih hi' h.2
        exact ⟨by simpa [runChars, hc'] using h1, by simpa [runChars, hc'] using h2⟩
    · have hvn : ¬ ∃ e i n q u, v.st = .tag e i (.quoted n q .url u) := by rw [hst]; exact hq
      have hv' := vChar_nonurl c hvn
      have hi' : RunInv (vChar v c) (bStep st c) [] := by
        rw [hv', hst]; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
      obtain ⟨h1, h2⟩ := ih hi' h.2
      have hr : runChars st cur (c :: cs) = runChars (bStep st c) [] cs :=
        runChars.eq_3 st cur c cs (fun e i n q u he => hq ⟨e, i, n, q, u, he⟩)
      rw [hr]
      exact ⟨h1, h2⟩

/-- 部品の列を読んだ結果（`SegsOk`）から、閉じた URL の値が、どれもスキームについて安全であることを取り出す。 -/
theorem segsOk_runs {P : Policy} (segs : List Seg) : ∀ {v : VS} {st : Html} {cur : List UPiece},
    eraseUrl v.st = v.st → RunInv v st cur → SegsOk P v segs →
      ∀ r ∈ urlRunsP st cur segs, Gp (flat r) (leadText r) := by
  induction segs with
  | nil => intro v st cur _ _ _ r hr; simp [urlRunsP] at hr
  | cons seg rest ih =>
    intro v st cur he hi h r hr
    cases seg with
    | text s =>
      simp only [SegsOk] at h
      obtain ⟨h1, h2⟩ := runChars_ok s.toList hi h.1
      have he' : eraseUrl (s.toList.foldl (vChar) v).st = (s.toList.foldl (vChar) v).st := by
        rw [foldl_vChar_st]; exact foldl_bStep_erased _ _ he
      simp only [urlRunsP, List.mem_append] at hr
      rcases hr with hr | hr
      · exact h1 r hr
      · exact ih he' h2 h.2 r hr
    | esc s =>
      simp only [SegsOk] at h
      obtain ⟨hv, _, h'⟩ := h
      obtain ⟨hst, hinv⟩ := hi
      have hfe : bFeed st (escape s) = st := by rw [← hst]; exact bFeed_escape' he (varPos_of_allowed hv) s
      simp only [urlRunsP, hfe] at hr
      have he' : eraseUrl (vData v s).st = (vData v s).st := by rw [vData_st]; exact he
      refine ih he' ⟨by rw [vData_st, hst], ?_⟩ h' r hr
      intro hu
      rw [if_pos hu]
      obtain ⟨hacc, hlead, _⟩ := hinv hu
      rw [vData_url (by rw [hst]; exact hu)]
      exact ⟨by simp [flat_append, hacc, flat, UPiece.chars], by rw [leadText_dat, hlead], by rw [hasDat_dat]⟩
    | raw s => simp [SegsOk] at h

/-! ### 主張の証明 -/

theorem attrKind_js {e n : List Char} (h : attrKind e n ≠ .js) : jsAttr e n = false := by
  cases hj : jsAttr e n with
  | false => rfl
  | true => exact absurd (by simp [attrKind, hj]) h

theorem styleData_ok {segs : List Seg} (h : ∀ p ∈ dataSpots segs, CssData p.1 p.2) :
    ∀ s ∈ styleData segs, ∀ c ∈ s.toList, cssChar c = true := by
  intro s hs
  simp only [styleData, List.mem_filterMap] at hs
  obtain ⟨p, hp, hm⟩ := hs
  have := h p hp
  revert hm this
  cases p with
  | mk st t =>
    simp only
    split
    · intro hm hc
      simp only [Option.some.injEq] at hm
      subst hm
      simpa [CssData, cssOk, List.all_eq_true] using hc
    · intro hm; simp at hm

/-- 出力の安全性（`Theorems.lean` の `render_output_safe` の証明）。 -/
theorem renderOutputSafeT {P : Policy} {src : String} {data : Value} {ps : List (String × String)} {out : String}
    (hps : PartialsSafe ps) (hj : ∀ nodes, Loads src nodes → NoUnsecureNodes nodes)
    (h : render src data ps P = .ok out) :
    ∃ segs : List Seg, out = String.join (segs.map Seg.out) ∧
      (∀ seg ∈ segs, (∃ s, seg = .text s) ∨ ∃ s, seg = .esc s) ∧
      (∀ st s, (st, s) ∈ dataSpots segs →
        st = .data ∨ st = .bogus ∨ st = .plaintext ∨
        (∃ name, st = .raw name 0 ∧ name ≠ "script".toList ∧ name ≠ "style".toList) ∨
        (∃ e i n q k u, st = .tag e i (.quoted n q k u) ∧ (jsAttr e n = false ∨ dataAllowed P n = true) ∧ extraForbidden P st = false)) ∧
      (∀ r ∈ urlRuns segs, ∀ sch, browserScheme (flat r) = some sch →
        sch ∈ ["http", "https", "mailto", "tel"].map String.toList ∨ browserScheme (leadText r) = some sch) ∧
      (∀ s ∈ styleData segs, ∀ c ∈ s.toList, cssChar c = true) := by
  obtain ⟨segs, ho, ht, hs⟩ := renderOutputSafe hps hj h
  have h1 := segsOk_spots segs (v := VS.start) rfl (KindOk_nonquoted (by simp [VS.start])) hs
  have h2 := segsOk_runs segs (v := VS.start) (st := .data) (cur := []) rfl
    ⟨rfl, fun h => by simp [inUrlValue] at h⟩ hs
  refine ⟨segs, ho, ht, ?_, ?_, styleData_ok (fun p hp => (h1 p hp).2.1)⟩
  · intro st s hp
    obtain ⟨hv, _, hk⟩ := h1 (st, s) hp
    simp only [varAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨hv, hj⟩, hx⟩ := hv
    cases st with
    | data => exact Or.inl rfl
    | bogus => exact Or.inr (Or.inl rfl)
    | plaintext => exact Or.inr (Or.inr (Or.inl rfl))
    | raw name k =>
      simp only [varPos, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hv
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨name, by rw [hv.1.1], hv.1.2, hv.2⟩)))
    | tag e i pos =>
      cases pos with
      | quoted n q k u =>
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨e, i, n, q, k, u, rfl, ?_, hx⟩)))
        have hk' := hk e i n q k u rfl
        by_cases hkj : k = .js
        · right
          subst hkj
          simpa [jsBlocked] using hj
        · left
          apply attrKind_js
          rw [← hk']
          exact hkj
      | _ => simp [varPos] at hv
    | _ => simp [varPos] at hv
  · intro r hr sch hb
    rcases h2 r hr sch hb with h' | h'
    · left; simpa [schemeOk] using h'
    · exact Or.inr h'

end Natsuzora
