import Natsuzora.ContextStatements

/-! 出力のトレース：成功した評価に、出力の部品の列を対応させる。

`render_output_safe` の部品の列が、実際の評価に由来することを、主張の型で要求するための関係。`EvalSegs` は、
参照仕様の評価の関係（`Spec/Eval.lean` の `Eval`）の、成功する規則だけを、同じ前提で並べたもので、出力の文字列の
代わりに部品の列を返す。テキストの節点はその文字列をテキストの部品（`.text`）に、変数展開は文字列化した値
（エスケープする前）をエスケープした部品（`.esc`）に、`unsecure` は値をそのままの部品（`.raw`）にする。

- `evalSegs_sound`、`evalSegs_complete`：トレースの部品を連結したものは、`Eval` の出力で、`Eval` が成功すれば、
  トレースがある。
- `evalSegs_values`：`unsecure` がなければ、どのトレースについても、部品を先頭から読むと、データは変数展開を
  書ける位置に入り、閉じる URL の値はスキームについて安全（`SegsOk`）。 -/

namespace Natsuzora

variable {P : Policy}

/-- 評価のトレース。`Eval` の成功する規則と 1 対 1 に対応し、出力の部品の列を返す。 -/
inductive EvalSegs (P : Policy) (ps : List (String × String)) :
    List String → Env → Html → Judge → List Seg → Prop where
  | text {stack : List String} {env : Env} {st : Html} {s : String} :
      EvalSegs P ps stack env st (.node (.text s)) [.text s]
  | var {stack : List String} {env : Env} {st : Html} {p : Path} {m : Modifier} {v : Value} {s : String}
      (h : ResolveSpec env p (.ok v)) (hs : StringifySpec m v (.ok s)) (hp : varAllowed P st = true)
      (hc : varOk st s = true) :
      EvalSegs P ps stack env st (.node (.var p m)) [.esc s]
  | unsecure {stack : List String} {env : Env} {st : Html} {p : Path} {v : Value} {s : String}
      (h : ResolveSpec env p (.ok v)) (hs : PlainSpec v (.ok s)) :
      EvalSegs P ps stack env st (.node (.unsecure p)) [.raw s]
  | if_then {stack : List String} {env : Env} {st : Html} {p : Path} {t : List Node} {b : Option (List Node)}
      {v : Value} {segs : List Seg} (h : ResolveSpec env p (.ok v)) (ht : TruthySpec v true)
      (hr : EvalSegs P ps stack env st (.nodes t) segs) :
      EvalSegs P ps stack env st (.node (.ifN p t b)) segs
  | if_else {stack : List String} {env : Env} {st : Html} {p : Path} {t b : List Node} {v : Value}
      {segs : List Seg} (h : ResolveSpec env p (.ok v)) (ht : TruthySpec v false)
      (hr : EvalSegs P ps stack env st (.nodes b) segs) :
      EvalSegs P ps stack env st (.node (.ifN p t (some b))) segs
  | if_empty {stack : List String} {env : Env} {st : Html} {p : Path} {t : List Node} {v : Value}
      (h : ResolveSpec env p (.ok v)) (ht : TruthySpec v false) :
      EvalSegs P ps stack env st (.node (.ifN p t none)) []
  | unless_skip {stack : List String} {env : Env} {st : Html} {p : Path} {body : List Node} {v : Value}
      (h : ResolveSpec env p (.ok v)) (ht : TruthySpec v true) :
      EvalSegs P ps stack env st (.node (.unlessN p body)) []
  | unless_body {stack : List String} {env : Env} {st : Html} {p : Path} {body : List Node} {v : Value}
      {segs : List Seg} (h : ResolveSpec env p (.ok v)) (ht : TruthySpec v false)
      (hr : EvalSegs P ps stack env st (.nodes body) segs) :
      EvalSegs P ps stack env st (.node (.unlessN p body)) segs
  | each_items {stack : List String} {env : Env} {st : Html} {p : Path} {name : String} {body : List Node}
      {items : List Value} {segs : List Seg} (h : ResolveSpec env p (.ok (.arr items)))
      (hr : EvalSegs P ps stack env (eachEntry P st body) (.each name body items) segs) :
      EvalSegs P ps stack env st (.node (.eachN p name body)) segs
  | include_ok {stack : List String} {env : Env} {st : Html} {name : String} {args : List (String × Path)}
      {src : String} {body : List Node} {bound : List (String × Value)} {segs : List Seg}
      (hc : name ∉ stack) (hl : Find name ps (some src)) (hb : Loads src body) (hk : partialOk P body = true)
      (ha : ArgsSpec env args (.ok bound))
      (hr : EvalSegs P ps (name :: stack) { env with scopes := bound :: env.scopes } .data (.nodes body) segs) :
      EvalSegs P ps stack env st (.node (.includeN name args)) segs
  | nodes_nil {stack : List String} {env : Env} {st : Html} : EvalSegs P ps stack env st (.nodes []) []
  | nodes_cons {stack : List String} {env : Env} {st : Html} {n : Node} {ns : List Node} {s1 s2 : List Seg}
      (h1 : EvalSegs P ps stack env st (.node n) s1)
      (h2 : EvalSegs P ps stack env (afterNode P st n) (.nodes ns) s2) :
      EvalSegs P ps stack env st (.nodes (n :: ns)) (s1 ++ s2)
  | each_nil {stack : List String} {env : Env} {st : Html} {name : String} {body : List Node} :
      EvalSegs P ps stack env st (.each name body []) []
  | each_cons {stack : List String} {env : Env} {st : Html} {name : String} {body : List Node} {it : Value}
      {its : List Value} {s1 s2 : List Seg} (hb : ¬ BindsSpec env name)
      (h1 : EvalSegs P ps stack { env with scopes := [(name, it)] :: env.scopes } st (.nodes body) s1)
      (h2 : EvalSegs P ps stack env st (.each name body its) s2) :
      EvalSegs P ps stack env st (.each name body (it :: its)) (s1 ++ s2)

/-- 描画のトレース：`render` の参照仕様（`RenderSpec` の `run`）の評価を、トレースにしたもの。 -/
def RenderSegs (P : Policy) (src : String) (data : Value) (ps : List (String × String)) (segs : List Seg) : Prop :=
  ∃ nodes kvs, Loads src nodes ∧ (analyzeNodes P .data nodes).isSome ∧ data = .obj kvs ∧ RootOk data ∧
    EvalSegs P ps [] { root := kvs } .data (.nodes nodes) segs

/-- トレースの部品を連結したものは、評価の出力である。 -/
theorem evalSegs_sound {ps : List (String × String)} {stack : List String} {env : Env} {st : Html} {j : Judge}
    {segs : List Seg} (h : EvalSegs P ps stack env st j segs) :
    Eval P ps stack env st j (.ok (String.join (segs.map Seg.out))) := by
  induction h with
  | text => simpa [Seg.out] using Eval.text
  | @var _ _ _ _ _ _ s h hs hp hc =>
    simpa [Seg.out] using Eval.var_ok h hs ((escape_iff s _).mp rfl) hp hc
  | unsecure h hs => simpa [Seg.out] using Eval.unsecure_ok h hs
  | if_then h ht _ ih => exact Eval.if_then h ht ih
  | if_else h ht _ ih => exact Eval.if_else h ht ih
  | if_empty h ht => simpa using Eval.if_empty h ht
  | unless_skip h ht => simpa using Eval.unless_skip h ht
  | unless_body h ht _ ih => exact Eval.unless_body h ht ih
  | each_items h _ ih => exact Eval.each_items h ih
  | include_ok hc hl hb hk ha _ ih => exact Eval.include_ok hc hl hb hk ha ih
  | nodes_nil => simpa using Eval.nodes_nil
  | nodes_cons _ _ ih1 ih2 => rw [join_segs_append]; exact Eval.nodes_cons_ok ih1 ih2
  | each_nil => simpa using Eval.each_nil
  | each_cons hb _ _ ih1 ih2 => rw [join_segs_append]; exact Eval.each_cons_ok hb ih1 ih2

/-- 評価が成功すれば、その出力を部品に分けたトレースがある。 -/
theorem evalSegs_complete {ps : List (String × String)} {stack : List String} {env : Env} {st : Html}
    {j : Judge} {r : Except Error String} (h : Eval P ps stack env st j r) :
    ∀ out, r = .ok out → ∃ segs, EvalSegs P ps stack env st j segs ∧ out = String.join (segs.map Seg.out) := by
  induction h with
  | @text _ _ _ s => intro out hr; cases hr; exact ⟨_, .text, by simp [Seg.out]⟩
  | @var_ok _ _ _ _ _ _ s h hs t he hp hc =>
    intro out hr; cases hr
    have : escape s = t := (escape_iff s t).mpr he
    exact ⟨_, .var h hs hp hc, by simp [Seg.out, this]⟩
  | unsecure_ok h hs => intro out hr; cases hr; exact ⟨_, .unsecure h hs, by simp [Seg.out]⟩
  | if_then h ht _ ih =>
    intro out hr; obtain ⟨segs, hs, ho⟩ := ih out hr; exact ⟨segs, .if_then h ht hs, ho⟩
  | if_else h ht _ ih =>
    intro out hr; obtain ⟨segs, hs, ho⟩ := ih out hr; exact ⟨segs, .if_else h ht hs, ho⟩
  | if_empty h ht => intro out hr; cases hr; exact ⟨[], .if_empty h ht, by simp⟩
  | unless_skip h ht => intro out hr; cases hr; exact ⟨[], .unless_skip h ht, by simp⟩
  | unless_body h ht _ ih =>
    intro out hr; obtain ⟨segs, hs, ho⟩ := ih out hr; exact ⟨segs, .unless_body h ht hs, ho⟩
  | each_items h _ ih =>
    intro out hr; obtain ⟨segs, hs, ho⟩ := ih out hr; exact ⟨segs, .each_items h hs, ho⟩
  | include_ok hc hl hb hk ha _ ih =>
    intro out hr; obtain ⟨segs, hs, ho⟩ := ih out hr; exact ⟨segs, .include_ok hc hl hb hk ha hs, ho⟩
  | nodes_nil => intro out hr; cases hr; exact ⟨[], .nodes_nil, by simp⟩
  | nodes_cons_ok _ _ ih1 ih2 =>
    intro out hr; cases hr
    obtain ⟨s1, h1, o1⟩ := ih1 _ rfl
    obtain ⟨s2, h2, o2⟩ := ih2 _ rfl
    exact ⟨s1 ++ s2, .nodes_cons h1 h2, by rw [join_segs_append, ← o1, ← o2]⟩
  | each_nil => intro out hr; cases hr; exact ⟨[], .each_nil, by simp⟩
  | each_cons_ok hb _ _ ih1 ih2 =>
    intro out hr; cases hr
    obtain ⟨s1, h1, o1⟩ := ih1 _ rfl
    obtain ⟨s2, h2, o2⟩ := ih2 _ rfl
    exact ⟨s1 ++ s2, .each_cons hb h1 h2, by rw [join_segs_append, ← o1, ← o2]⟩
  | _ => intro out hr; cases hr

/-- どのトレースについても：`unsecure` を使わないとき、部品の列を、解析の状態と対応する状態から読むと、データは、
変数展開を書ける位置に入り、閉じる URL の値は、どれもスキームについて安全で、終わりの状態は、解析の終わりの状態に
対応する。 -/
theorem evalSegs_values (ps : List (String × String)) (hps : PartialsSafe ps)
    {stack : List String} {env : Env} {st : Html} {j : Judge} {segs : List Seg}
    (h : EvalSegs P ps stack env st j segs) :
    ∀ e, EndsV P st j e → JSafe j → ∀ v, Rel st v →
      (∀ seg ∈ segs, (∃ s, seg = .text s) ∨ ∃ s, seg = .esc s) ∧
        SegsOk P v segs ∧ Rel e (vRun P v segs) := by
  induction h with
  | @text _ _ st s =>
    intro e he _ v hv
    have hf := analyzeNode_text (show analyzeNode P st (.text s) = some e from he)
    obtain ⟨h1, h2⟩ := charsOk_feed s.toList (show s.toList.foldlM (htmlStep P) st = some e from hf) hv
    exact ⟨by simp, by simp [SegsOk, h1], by simpa [vRun, vSeg] using h2⟩
  | @var _ _ st _ _ _ s _ _ hp hc =>
    intro e he _ v hv
    obtain ⟨hvp, rfl⟩ := analyzeNode_var (show analyzeNode P st (.var _ _) = some e from he)
    refine ⟨by simp, ?_, ?_⟩
    · simp only [SegsOk, and_true]
      rw [(Rel_eq_st hv)]; exact ⟨(varAllowed_eraseUrl st).trans hvp, cssData_of_varOk hc⟩
    · simpa [vRun, vSeg] using vData_rel hv hc
  | unsecure => intro e he hj v hv; simp [JSafe, NoUnsecureNode] at hj
  | @if_then stack env st p t b v segs hres ht _ ih =>
    intro e he hj w hw
    obtain ⟨a, ha, hb⟩ := analyzeNode_ifN' (show analyzeNode P st (.ifN p t b) = some e from he)
    obtain ⟨hs, hk, hrel⟩ := ih a ha (by simp only [JSafe, NoUnsecureNode] at hj ⊢; exact hj.1) w hw
    refine ⟨hs, hk, ?_⟩
    cases b with
    | none => exact Rel_join_left hrel hb
    | some bl => obtain ⟨bb, _, hjn⟩ := hb; exact Rel_join_left hrel hjn
  | @if_else stack env st p t b' v segs hres ht _ ih =>
    intro e he hj w hw
    obtain ⟨a, ha, bb, hbb, hjn⟩ := analyzeNode_ifN' (show analyzeNode P st (.ifN p t (some b')) = some e from he)
    obtain ⟨hs, hk, hrel⟩ := ih bb hbb
      (by simp only [JSafe, NoUnsecureNode, NoUnsecureOpt] at hj ⊢; exact hj.2) w hw
    exact ⟨hs, hk, Rel_join_right hrel hjn⟩
  | @if_empty stack env st p t v hres ht =>
    intro e he hj w hw
    obtain ⟨a, ha, hjn⟩ := analyzeNode_ifN' (show analyzeNode P st (.ifN p t none) = some e from he)
    exact ⟨by simp, by simp [SegsOk], by simpa [vRun] using Rel_join_right hw hjn⟩
  | @unless_skip stack env st p body v hres ht =>
    intro e he hj w hw
    obtain ⟨a, ha, hjn⟩ := analyzeNode_unlessN' (show analyzeNode P st (.unlessN p body) = some e from he)
    exact ⟨by simp, by simp [SegsOk], by simpa [vRun] using Rel_join_right hw hjn⟩
  | @unless_body stack env st p body v segs hres ht _ ih =>
    intro e he hj w hw
    obtain ⟨a, ha, hjn⟩ := analyzeNode_unlessN' (show analyzeNode P st (.unlessN p body) = some e from he)
    obtain ⟨hs, hk, hrel⟩ := ih a ha (by simpa [JSafe, NoUnsecureNode] using hj) w hw
    exact ⟨hs, hk, Rel_join_left hrel hjn⟩
  | @each_items stack env st p name body items segs hres _ ih =>
    intro e he hj w hw
    obtain ⟨a, a1, ha, hja, ha1, hja1, hee⟩ :=
      analyzeNode_eachN' (show analyzeNode P st (.eachN p name body) = some e from he)
    have hw1 : Rel (eachEntry P st body) w := Rel_join_left hw hja
    obtain ⟨hs, hk, hrel⟩ := ih (eachEntry P st body) ⟨⟨a1, ha1, hja1⟩, rfl⟩
      (by simpa [JSafe, NoUnsecureNode] using hj) w hw1
    exact ⟨hs, hk, by rw [hee]; exact hrel⟩
  | @include_ok stack env st name args src body bound segs hc hl hb hk ha _ ih =>
    intro e he hj w hw
    obtain ⟨rfl, rfl⟩ := analyzeNode_includeN (show analyzeNode P st (.includeN name args) = some e from he)
    have hk' : analyzeNodes P .data body = some .data := by simpa [partialOk] using hk
    have hsafe : JSafe (.nodes body) := by
      simpa [JSafe] using hps name src body
        (lookup_mem_pair ps name src ((lookup_iff _ _ _).mpr hl)) ((loadsI_iff _ _).mpr hb)
    exact ih .data hk' hsafe w hw
  | @nodes_nil stack env st =>
    intro e he _ w hw
    have : st = e := by simpa [EndsV, analyzeNodes] using he
    subst this
    exact ⟨by simp, by simp [SegsOk], by simpa [vRun] using hw⟩
  | @nodes_cons stack env st n ns s1 s2 _ _ ih1 ih2 =>
    intro e he hj w hw
    obtain ⟨m, hm, hrest⟩ := analyzeNodes_cons (show analyzeNodes P st (n :: ns) = some e from he)
    have hj' : JSafe (.node n) ∧ JSafe (.nodes ns) := by simpa only [JSafe, NoUnsecureNodes] using hj
    obtain ⟨t1, k1, r1⟩ := ih1 m hm hj'.1 w hw
    rw [afterNode_eq hm] at ih2
    obtain ⟨t2, k2, r2⟩ := ih2 e hrest hj'.2 (vRun P w s1) r1
    refine ⟨?_, SegsOk_append k1 k2, by rw [vRun_append]; exact r2⟩
    intro seg hseg
    rcases List.mem_append.mp hseg with hs | hs
    · exact t1 seg hs
    · exact t2 seg hs
  | @each_nil stack env st name body =>
    intro e he _ w hw
    exact ⟨by simp, by simp [SegsOk], by simpa [vRun, he.2] using hw⟩
  | @each_cons stack env st name body it its s1 s2 hb _ _ ih1 ih2 =>
    intro e he hj w hw
    obtain ⟨⟨a1, ha1, hja1⟩, hee⟩ := he
    have hj' : JSafe (.nodes body) := by simpa [JSafe] using hj
    obtain ⟨t1, k1, r1⟩ := ih1 a1 ha1 hj' w hw
    have r1' : Rel st (vRun P w s1) := Rel_join_right r1 hja1
    obtain ⟨t2, k2, r2⟩ := ih2 e ⟨⟨a1, ha1, hja1⟩, hee⟩ hj (vRun P w s1) r1'
    refine ⟨?_, SegsOk_append k1 k2, by rw [vRun_append]; exact r2⟩
    intro seg hseg
    rcases List.mem_append.mp hseg with hs | hs
    · exact t1 seg hs
    · exact t2 seg hs

/-- 描画のトレースの部品を連結したものは、`render` の出力である。 -/
theorem renderSegs_sound {src : String} {data : Value} {ps : List (String × String)} {segs : List Seg}
    (h : RenderSegs P src data ps segs) : render src data ps P = .ok (String.join (segs.map Seg.out)) := by
  obtain ⟨nodes, kvs, hl, hk, hd, hv, he⟩ := h
  exact (render_iff_I src data ps P _).mpr (RenderSpec.run nodes kvs _ hl hk hd hv (evalSegs_sound he))

/-- `render` が成功すれば、その出力を部品に分けた描画のトレースがある。 -/
theorem renderSegs_complete {src : String} {data : Value} {ps : List (String × String)} {out : String}
    (h : render src data ps P = .ok out) :
    ∃ segs, RenderSegs P src data ps segs ∧ out = String.join (segs.map Seg.out) := by
  have hspec := (render_iff_I src data ps P (.ok out)).mp h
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
      subst ho
      obtain ⟨segs, hs, ho⟩ := evalSegs_complete he _ rfl
      exact ⟨segs, ⟨nodes, kvs, hl, hk, hd, hv, hs⟩, ho⟩

/-- どの描画のトレースについても（`unsecure` を使わないテンプレート）、部品はテキストかエスケープしたデータで、
先頭から読むと、データは変数展開を書ける位置に入り、閉じる URL の値はスキームについて安全。 -/
theorem renderSegs_safe {src : String} {data : Value} {ps : List (String × String)} {segs : List Seg}
    (hps : PartialsSafe ps) (hj : ∀ nodes, Loads src nodes → NoUnsecureNodes nodes)
    (h : RenderSegs P src data ps segs) :
    (∀ seg ∈ segs, (∃ s, seg = .text s) ∨ ∃ s, seg = .esc s) ∧ SegsOk P VS.start segs := by
  obtain ⟨nodes, kvs, hl, hk, _, _, he⟩ := h
  obtain ⟨e, he'⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨ht, hs, _⟩ := evalSegs_values ps hps he e he' (by simpa [JSafe] using hj nodes hl)
    VS.start ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨ht, hs⟩

end Natsuzora
