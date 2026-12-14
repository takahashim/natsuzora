import Natsuzora.ContextValue
import Natsuzora.ContextTighten

/-! 出力の安全性の主張に使う、読みやすい定義と、その証明（`Theorems.lean` の第1層と第2層）。

出力を、部品（テキストと、エスケープしたデータ）の列として、先頭から読む。
- `dataSpotsOf P segs`：データの部品ごとに、その直前まで読んだ状態と、データ（エスケープする前）の組。
- `cssDataOf P segs`：CSS の値の属性（既定は `style`）の中に入ったデータ。
- `urlRunsOf P segs`：閉じる引用符で終わった URL の属性の値ごとに、値を、テンプレートのテキストとデータ（元の文字列）の
  列（`UPiece`）として。値の文字列は `flat`、最初のデータより前のテンプレートのテキストは `leadText`（`ContextUrl.lean`）。
既定の方針の名前は、`dataSpots`、`styleData`、`urlRuns`。 -/

namespace Natsuzora

/-- データの部品ごとに、出力を先頭からその直前まで読んだ状態（`bFeed`）と、データの組。 -/
def dataSpotsP (P : Policy) : Html → List Seg → List (Html × String)
  | _, [] => []
  | b, seg :: r =>
    (match seg with
      | .esc s => [(b, s)]
      | _ => []) ++ dataSpotsP P (bFeed P b seg.out) r

def dataSpotsOf (P : Policy) (segs : List Seg) : List (Html × String) := dataSpotsP P .data segs

/-- CSS の値の属性の、引用符で囲んだ値の中に入ったデータ。 -/
def cssDataOf (P : Policy) (segs : List Seg) : List String :=
  (dataSpotsOf P segs).filterMap fun p =>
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
def runChars (P : Policy) : Html → List UPiece → List Char → List (List UPiece) × Html × List UPiece
  | st, cur, [] => ([], st, cur)
  | st, cur, c :: cs =>
    match st with
    | .tag _ _ (.quoted _ q .url _) =>
      if c == quoteChar q then
        let r := runChars P (bStep P st c) [] cs
        (cur :: r.1, r.2)
      else runChars P (bStep P st c) (cur ++ [.txt (String.singleton c)]) cs
    | _ => runChars P (bStep P st c) [] cs

/-- 出力の部品の列を先頭から読み、閉じた URL の属性の値を集める。データの部品は、URL の値の中なら、元の文字列として
値に足す（ブラウザは、エスケープした文字参照を戻して読む）。 -/
def urlRunsP (P : Policy) : Html → List UPiece → List Seg → List (List UPiece)
  | _, _, [] => []
  | st, cur, .text s :: r =>
    let x := runChars P st cur s.toList
    x.1 ++ urlRunsP P x.2.1 x.2.2 r
  | st, cur, .esc s :: r =>
    urlRunsP P (bFeed P st (escape s)) (if inUrlValue st then cur ++ [.dat s] else []) r
  | st, cur, .raw s :: r =>
    let x := runChars P st cur s.toList
    x.1 ++ urlRunsP P x.2.1 x.2.2 r

/-- 閉じた URL の属性の値の一覧。値 `r` の文字列は `flat r`、最初のデータより前のテンプレートのテキストは `leadText r`。 -/
def urlRunsOf (P : Policy) (segs : List Seg) : List (List UPiece) := urlRunsP P .data [] segs

/-- 既定の方針で読んだ、データの位置。 -/
def dataSpots (segs : List Seg) : List (Html × String) := dataSpotsOf defaultPolicy segs
/-- 既定の方針で読んだ、`style` 属性の値の中のデータ。 -/
def styleData (segs : List Seg) : List String := cssDataOf defaultPolicy segs
/-- 既定の方針で読んだ、URL の属性の値。 -/
def urlRuns (segs : List Seg) : List (List UPiece) := urlRunsOf defaultPolicy segs

/-- 既定の方針が、値に変数展開を書けなくする属性（§4.7.7 の表）。`e` は要素名、`n` は属性名（小文字）。`n` と、
比べる名前 `compareName n`（`data-` や `xlink:` を除いたもの）で比べる。 -/
def defaultForbidden (e n : List Char) : Bool :=
  let m := compareName n
  -- `script` の `src` と `href`、`base` の `href`
  ([("script", "src"), ("script", "href"), ("base", "href")].any fun (x, a) =>
    x.toList == e && (a.toList == n || a.toList == m)) ||
  -- `srcdoc`、SVG のアニメーションの値
  (["srcdoc", "to", "from", "values", "by"].any fun a => a.toList == n) ||
  (["srcdoc", "to", "from", "values", "by"].any fun a => a.toList == m) ||
  -- `on` で始まる（イベントハンドラ）
  ("on".toList.isPrefixOf n || "on".toList.isPrefixOf m)

/-! ### 読む状態の性質 -/

/-- 引用符で囲んだ値の状態の分類は、その方針が要素名と属性名から決めたもの。 -/
def KindOk (P : Policy) (st : Html) : Prop :=
  ∀ e i n q k u, st = .tag e i (.quoted n q k u) → k = attrKind P e n

theorem vChar_st (P : Policy) (v : VS) (c : Char) : (vChar P v c).st = bStep P v.st c := by
  unfold vChar; split
  · split <;> rfl
  · rfl

theorem foldl_vChar_st (P : Policy) (l : List Char) : ∀ (v : VS),
    (l.foldl (vChar P) v).st = l.foldl (bStep P) v.st := by
  induction l with
  | nil => intro v; rfl
  | cons c l ih => intro v; simp only [List.foldl_cons]; rw [ih, vChar_st]

theorem vData_st (v : VS) (s : String) : (vData v s).st = v.st := by
  unfold vData; split <;> rfl

theorem bStep_erased (P : Policy) (x : Html) (c : Char) : eraseUrl (bStep P x c) = bStep P x c := by
  unfold bStep; exact eraseUrl_idem _

theorem foldl_bStep_erased (P : Policy) (l : List Char) : ∀ (x : Html), eraseUrl x = x →
    eraseUrl (l.foldl (bStep P) x) = l.foldl (bStep P) x := by
  induction l with
  | nil => intro x h; exact h
  | cons c l ih => intro x _; exact ih _ (bStep_erased P x c)

theorem KindOk_erase {P : Policy} {x : Html} (h : KindOk P x) : KindOk P (eraseUrl x) := by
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

theorem KindOk_nonquoted {P : Policy} {x : Html} (h : ¬ ∃ e i n q k u, x = .tag e i (.quoted n q k u)) :
    KindOk P x := fun e i n q k u he => absurd ⟨e, i, n, q, k, u, he⟩ h

theorem KindOk_htmlStep {P : Policy} {x y : Html} {c : Char} (hx : KindOk P x)
    (hq : ¬ ∃ e i n q k u, x = .tag e i (.quoted n q k u)) (h : htmlStep P x c = some y) :
    KindOk P y := by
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

theorem KindOk_bStep {P : Policy} {x : Html} (hx : KindOk P x) (c : Char) : KindOk P (bStep P x c) := by
  unfold bStep
  apply KindOk_erase
  split
  · split
    · exact KindOk_nonquoted (by simp)
    · exact hx
  · rename_i hne
    have hq : ¬ ∃ e i n q k u, x = .tag e i (.quoted n q k u) := by
      rintro ⟨e, i, n, q, k, u, rfl⟩; exact hne _ _ _ _ _ _ rfl
    cases h : htmlStep P x c with
    | none => exact hx
    | some y => exact KindOk_htmlStep hx hq h

theorem KindOk_foldl {P : Policy} (l : List Char) : ∀ {x : Html}, KindOk P x → KindOk P (l.foldl (bStep P) x) := by
  induction l with
  | nil => intro x h; exact h
  | cons c l ih => intro x h; exact ih (KindOk_bStep h c)

/-! ### 部品の列を読んだ結果から、読みやすい主張へ -/

theorem bFeed_escape' {P : Policy} {x : Html} (he : eraseUrl x = x) (hv : varPos x = true) (s : String) :
    bFeed P x (escape s) = x := by
  have := bFeed_escape (P := P) (st := x) hv s
  rwa [he] at this

/-- 部品の列を読んだ結果（`SegsOk`）から、データの位置と、CSS の値のデータについての主張を取り出す。 -/
theorem segsOk_spots {P : Policy} (segs : List Seg) : ∀ {v : VS}, eraseUrl v.st = v.st → KindOk P v.st →
    SegsOk P v segs →
      ∀ p ∈ dataSpotsP P v.st segs, varPos p.1 = true ∧ CssData p.1 p.2 ∧ KindOk P p.1 := by
  induction segs with
  | nil => intro v _ _ _; simp [dataSpotsP]
  | cons seg r ih =>
    intro v he hk h
    cases seg with
    | text s =>
      simp only [SegsOk] at h
      have hst : (s.toList.foldl (vChar P) v).st = bFeed P v.st s := by
        rw [foldl_vChar_st]; rfl
      have he' : eraseUrl (s.toList.foldl (vChar P) v).st = (s.toList.foldl (vChar P) v).st := by
        rw [foldl_vChar_st]; exact foldl_bStep_erased P _ _ he
      have hk' : KindOk P (s.toList.foldl (vChar P) v).st := by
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
      have hk' : KindOk P (vData v s).st := by rw [vData_st]; exact hk
      have h1 := ih he' hk' h'
      rw [vData_st] at h1
      intro p hp
      simp only [dataSpotsP, Seg.out, List.singleton_append, List.mem_cons] at hp
      rw [bFeed_escape' he hv] at hp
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

theorem vChar_url {P : Policy} {v : VS} {c : Char} {e : List Char} {i : Bool} {n : List Char} {q : Quote}
    {u : UrlPos} (hv : v.st = .tag e i (.quoted n q .url u)) :
    vChar P v c = if c == quoteChar q then ⟨bStep P v.st c, [], [], false⟩
      else ⟨bStep P v.st c, v.acc ++ [c], if v.seen then v.lead else v.lead ++ [c], v.seen⟩ := by
  unfold vChar; rw [hv]

theorem runChars_ok {P : Policy} (cs : List Char) : ∀ {v : VS} {st : Html} {cur : List UPiece},
    RunInv v st cur → charsOk P v cs →
      (∀ r ∈ (runChars P st cur cs).1, Gp P (flat r) (leadText r)) ∧
      RunInv (cs.foldl (vChar P) v) (runChars P st cur cs).2.1 (runChars P st cur cs).2.2 := by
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
      · have hv' : vChar P v c = ⟨bStep P v.st c, [], [], false⟩ := by rw [vChar_url hst, if_pos hc]
        have hi' : RunInv (vChar P v c) (bStep P (.tag e i (.quoted n q .url u)) c) [] := by
          rw [hv', hst]; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
        obtain ⟨h1, h2⟩ := ih hi' h.2
        refine ⟨?_, by simpa [runChars, hc] using h2⟩
        intro r hr
        simp only [runChars, hc, ite_true, List.mem_cons] at hr
        rcases hr with rfl | hr
        · rw [← hacc, ← hlead]; exact hchk hc
        · exact h1 r hr
      · have hc' : (c == quoteChar q) = false := by simpa using hc
        have hv' : vChar P v c = ⟨bStep P v.st c, v.acc ++ [c], if v.seen then v.lead else v.lead ++ [c], v.seen⟩ := by
          rw [vChar_url hst, if_neg hc]
        have hi' : RunInv (vChar P v c) (bStep P (.tag e i (.quoted n q .url u)) c)
            (cur ++ [.txt (String.singleton c)]) := by
          rw [hv', hst]
          refine ⟨rfl, fun _ => ⟨?_, ?_, ?_⟩⟩
          · simp [flat_append, hacc, flat, UPiece.chars]
          · rw [leadText_txt, hlead, hseen]; cases hasDat cur <;> simp
          · rw [hasDat_txt, hseen]
        obtain ⟨h1, h2⟩ := ih hi' h.2
        exact ⟨by simpa [runChars, hc'] using h1, by simpa [runChars, hc'] using h2⟩
    · have hvn : ¬ ∃ e i n q u, v.st = .tag e i (.quoted n q .url u) := by rw [hst]; exact hq
      have hv' := vChar_nonurl (P := P) c hvn
      have hi' : RunInv (vChar P v c) (bStep P st c) [] := by
        rw [hv', hst]; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
      obtain ⟨h1, h2⟩ := ih hi' h.2
      have hr : runChars P st cur (c :: cs) = runChars P (bStep P st c) [] cs :=
        runChars.eq_3 P st cur c cs (fun e i n q u he => hq ⟨e, i, n, q, u, he⟩)
      rw [hr]
      exact ⟨h1, h2⟩

/-- 部品の列を読んだ結果（`SegsOk`）から、閉じた URL の値が、どれもスキームについて安全であることを取り出す。 -/
theorem segsOk_runs {P : Policy} (segs : List Seg) : ∀ {v : VS} {st : Html} {cur : List UPiece},
    eraseUrl v.st = v.st → RunInv v st cur → SegsOk P v segs →
      ∀ r ∈ urlRunsP P st cur segs, Gp P (flat r) (leadText r) := by
  induction segs with
  | nil => intro v st cur _ _ _ r hr; simp [urlRunsP] at hr
  | cons seg rest ih =>
    intro v st cur he hi h r hr
    cases seg with
    | text s =>
      simp only [SegsOk] at h
      obtain ⟨h1, h2⟩ := runChars_ok s.toList hi h.1
      have he' : eraseUrl (s.toList.foldl (vChar P) v).st = (s.toList.foldl (vChar P) v).st := by
        rw [foldl_vChar_st]; exact foldl_bStep_erased P _ _ he
      simp only [urlRunsP, List.mem_append] at hr
      rcases hr with hr | hr
      · exact h1 r hr
      · exact ih he' h2 h.2 r hr
    | esc s =>
      simp only [SegsOk] at h
      obtain ⟨hv, _, h'⟩ := h
      obtain ⟨hst, hinv⟩ := hi
      have hfe : bFeed P st (escape s) = st := by rw [← hst]; exact bFeed_escape' he hv s
      simp only [urlRunsP, hfe] at hr
      have he' : eraseUrl (vData v s).st = (vData v s).st := by rw [vData_st]; exact he
      refine ih he' ⟨by rw [vData_st, hst], ?_⟩ h' r hr
      intro hu
      rw [if_pos hu]
      obtain ⟨hacc, hlead, _⟩ := hinv hu
      rw [vData_url (by rw [hst]; exact hu)]
      exact ⟨by simp [flat_append, hacc, flat, UPiece.chars], by rw [leadText_dat, hlead], by rw [hasDat_dat]⟩
    | raw s => simp [SegsOk] at h

/-! ### 既定の方針 -/

theorem defaultCond (e n : List Char) :
    (defaultPolicy.forbiddenElemAttrs.any (fun ab => lowerName ab.1 == e && (lowerName ab.2 == n || lowerName ab.2 == compareName n)) ||
      inNames defaultPolicy.forbiddenAttrs n || inNames defaultPolicy.forbiddenAttrs (compareName n) ||
      defaultPolicy.forbiddenPrefixes.any (fun a => (lowerName a).isPrefixOf n || (lowerName a).isPrefixOf (compareName n))) =
    defaultForbidden e n := by
  have l1 : lowerName "script".toList = "script".toList := by decide
  have l2 : lowerName "src".toList = "src".toList := by decide
  have l3 : lowerName "href".toList = "href".toList := by decide
  have l4 : lowerName "base".toList = "base".toList := by decide
  have l5 : lowerName "srcdoc".toList = "srcdoc".toList := by decide
  have l6 : lowerName "to".toList = "to".toList := by decide
  have l7 : lowerName "from".toList = "from".toList := by decide
  have l8 : lowerName "values".toList = "values".toList := by decide
  have l9 : lowerName "by".toList = "by".toList := by decide
  have l10 : lowerName "on".toList = "on".toList := by decide
  simp only [defaultPolicy, defaultForbidden, inNames, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
    l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, Bool.or_false]

theorem schemes_default (sch : List Char) (h : inNames defaultPolicy.schemes sch = true) :
    sch ∈ ["http", "https", "mailto", "tel"].map String.toList := by
  have l1 : lowerName "http".toList = "http".toList := by decide
  have l2 : lowerName "https".toList = "https".toList := by decide
  have l3 : lowerName "mailto".toList = "mailto".toList := by decide
  have l4 : lowerName "tel".toList = "tel".toList := by decide
  simp only [defaultPolicy, inNames, List.map_cons, List.map_nil, List.any_cons, List.any_nil, l1, l2, l3, l4,
    Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with h | h | h | h <;> subst h <;> decide

theorem defaultForbidden_kind {e n : List Char} (h : defaultForbidden e n = true) :
    attrKind defaultPolicy e n = .forbidden ∨ attrKind defaultPolicy e n = .forbiddenUrl := by
  unfold attrKind
  simp only
  rw [defaultCond, if_pos h]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl

/-! ### 第2層と第1層の主張の証明 -/

theorem cssDataOf_ok {P : Policy} {segs : List Seg} (h : ∀ p ∈ dataSpotsOf P segs, CssData p.1 p.2) :
    ∀ s ∈ cssDataOf P segs, cssOk s = true := by
  intro s hs
  simp only [cssDataOf, List.mem_filterMap] at hs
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
      simpa [CssData] using hc
    · intro hm; simp at hm

/-- 一般の方針の出力の安全性（第2層の主張の本体）。 -/
theorem renderOutputSafeP {src : String} {data : Value} {ps : List (String × String)} {out : String}
    (hps : PartialsSafe ps) (hj : ∀ nodes, Loads src nodes → NoUnsecureNodes nodes)
    (h : render src data ps P = .ok out) :
    ∃ segs : List Seg, out = String.join (segs.map Seg.out) ∧
      (∀ seg ∈ segs, (∃ s, seg = .text s) ∨ ∃ s, seg = .esc s) ∧
      (∀ p ∈ dataSpotsOf P segs, varPos p.1 = true ∧ KindOk P p.1) ∧
      (∀ s ∈ cssDataOf P segs, cssOk s = true) ∧
      (∀ r ∈ urlRunsOf P segs, ∀ sch, browserScheme (flat r) = some sch →
        schemeOk P sch = true ∨ browserScheme (leadText r) = some sch) := by
  obtain ⟨segs, ho, ht, hs⟩ := renderOutputSafe hps hj h
  have h1 := segsOk_spots (P := P) segs (v := VS.start) rfl (KindOk_nonquoted (by simp [VS.start])) hs
  have h2 := segsOk_runs (P := P) segs (v := VS.start) (st := .data) (cur := []) rfl
    ⟨rfl, fun h => by simp [inUrlValue] at h⟩ hs
  refine ⟨segs, ho, ht, fun p hp => ⟨(h1 p hp).1, (h1 p hp).2.2⟩,
    cssDataOf_ok (fun p hp => (h1 p hp).2.1), fun r hr sch hb => h2 r hr sch hb⟩

/-- 既定の方針の出力の安全性（第1層の主張の本体）。 -/
theorem defaultOutputSafe {src : String} {data : Value} {ps : List (String × String)} {out : String}
    (hps : PartialsSafe ps) (hj : ∀ nodes, Loads src nodes → NoUnsecureNodes nodes)
    (h : render src data ps defaultPolicy = .ok out) :
    ∃ segs : List Seg, out = String.join (segs.map Seg.out) ∧
      (∀ seg ∈ segs, (∃ s, seg = .text s) ∨ ∃ s, seg = .esc s) ∧
      (∀ st s, (st, s) ∈ dataSpots segs →
        st = .data ∨ st = .bogus ∨ st = .plaintext ∨
        (∃ name, st = .raw name 0 ∧ name ≠ "script".toList ∧ name ≠ "style".toList) ∨
        (∃ e i n q k u, st = .tag e i (.quoted n q k u) ∧ defaultForbidden e n = false)) ∧
      (∀ r ∈ urlRuns segs, ∀ sch, browserScheme (flat r) = some sch →
        sch ∈ ["http", "https", "mailto", "tel"].map String.toList ∨ browserScheme (leadText r) = some sch) ∧
      (∀ s, s ∈ styleData segs → cssOk s = true) := by
  obtain ⟨segs, ho, ht, h1, h2, h3⟩ := renderOutputSafeP (P := defaultPolicy) hps hj h
  refine ⟨segs, ho, ht, ?_, ?_, h2⟩
  · intro st s hp
    obtain ⟨hv, hk⟩ := h1 (st, s) hp
    simp only at hv hk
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
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨e, i, n, q, k, u, rfl, ?_⟩)))
        have hk' := hk e i n q k u rfl
        cases hd : defaultForbidden e n with
        | false => rfl
        | true =>
          rcases defaultForbidden_kind hd with h' | h' <;> rw [← hk'] at h' <;> subst h' <;>
            simp [varPos] at hv
      | _ => simp [varPos] at hv
    | _ => simp [varPos] at hv
  · intro r hr sch hb
    rcases h3 r hr sch hb with h' | h'
    · left
      simp only [schemeOk, Bool.and_eq_true] at h'
      exact schemes_default sch h'.2
    · exact Or.inr h'

end Natsuzora
