import Natsuzora.Spec.Render
import Natsuzora.Spec.Eval
import Natsuzora.PrimSpec
import Natsuzora.SemanticsProperties

/-! 評価の参照仕様を、実装の関数に頼らない形に書き直したもの（`spec/formal.md` の独立性の節）。

`Semantics.lean` の `EvalF` は、名前解決、文字列化、エスケープ、真偽判定、重なりの検査、パーシャルの
探索、引数の評価に、実装の関数（`Env.resolve`、`stringifyWith`、`escape` など）を使っていた。
この `Eval` は、それらをすべて `PrimSpec.lean` の関係（`spec.md` の表を、そのまま関係にしたもの）で
置き換え、さらに trim を `TrimSpec.lean` の `trimSpec`（2 つの走査）で書く。実装の関数を、参照仕様が
一つも使わないことの、対応する定理は `eval_iff`、`renderSpecI_iff`、`render_iff_I` である。 -/

namespace Natsuzora

variable {P : Policy}

theorem tokOkI_iff (t : Tok) : TokOkF t ↔ TokOk t := by
  cases t with
  | text s => rfl
  | tag l r inner =>
    simp only [TokOkF, TokOk, splitTrim_iff]

theorem wfToksI_iff : ∀ ts : List Tok, WFToksF ts ↔ WFToks ts
  | [] => Iff.rfl
  | [t] => tokOkI_iff t
  | t1 :: t2 :: r => by
    unfold WFToksF WFToks
    rw [tokOkI_iff t1, wfToksI_iff (t2 :: r)]

theorem loadsI_iff (src : String) (nodes : List Node) : LoadsF src nodes ↔ Loads src nodes := by
  rw [loads_iff_trimSpec]
  unfold Loads
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    exact ⟨t, _, (wfToksI_iff t).mp h1, h2, (trimRel_iff _ _).mpr rfl, h3⟩
  · rintro ⟨t, items, h1, h2, h3, h4⟩
    have := (trimRel_iff _ _).mp h3
    subst this
    exact ⟨t, (wfToksI_iff t).mpr h1, h2, h4⟩

theorem binds_false_f {env : Env} {name : String} (h : env.binds name = false) :
    ¬ BindsSpec env name := fun hb => by
  have := (binds_iff env name).mpr hb; rw [h] at this; cases this

theorem binds_false_b {env : Env} {name : String} (h : ¬ BindsSpec env name) :
    env.binds name = false := by
  cases hb : env.binds name with
  | false => rfl
  | true => exact absurd ((binds_iff env name).mp hb) h

theorem nloads_f {src : String} (h : ¬ ∃ body, LoadsF src body) : ¬ ∃ body, Loads src body :=
  fun ⟨b, hb⟩ => h ⟨b, (loadsI_iff _ _).mpr hb⟩

theorem nloads_b {src : String} (h : ¬ ∃ body, Loads src body) : ¬ ∃ body, LoadsF src body :=
  fun ⟨b, hb⟩ => h ⟨b, (loadsI_iff _ _).mp hb⟩

theorem eval_forward {ps : List (String × String)} {stack : List String} {env : Env} {st : Html} {j : Judge}
    {r : Except Error String} (h : EvalF P ps stack env st j r) : Eval P ps stack env st j r := by
  induction h with
    | text stack env st s => exact Eval.text stack env st s
    | var_unresolved stack env st p m e h => exact Eval.var_unresolved stack env st p m e (((resolve_iff _ _ _).mp) h)
    | var_ok stack env st p m v s h hs hp hc => exact Eval.var_ok stack env st p m v s (((resolve_iff _ _ _).mp) h) (((stringifyWith_iff _ _ _).mp) hs) _ ((escape_iff s _).mp rfl) hp hc
    | var_context stack env st p m v s h hs hc => exact Eval.var_context stack env st p m v s (((resolve_iff _ _ _).mp) h) (((stringifyWith_iff _ _ _).mp) hs) hc
    | var_stringify_error stack env st p m v e h hs => exact Eval.var_stringify_error stack env st p m v e (((resolve_iff _ _ _).mp) h) (((stringifyWith_iff _ _ _).mp) hs)
    | unsecure_unresolved stack env st p e h => exact Eval.unsecure_unresolved stack env st p e (((resolve_iff _ _ _).mp) h)
    | unsecure_ok stack env st p v s h hs => exact Eval.unsecure_ok stack env st p v s (((resolve_iff _ _ _).mp) h) (((stringify_iff _ _).mp) hs)
    | unsecure_stringify_error stack env st p v e h hs => exact Eval.unsecure_stringify_error stack env st p v e (((resolve_iff _ _ _).mp) h) (((stringify_iff _ _).mp) hs)
    | if_unresolved stack env st p t b e h => exact Eval.if_unresolved stack env st p t b e (((resolve_iff _ _ _).mp) h)
    | if_then stack env st p t b v r h ht hr ih_hr => exact Eval.if_then stack env st p t b v r (((resolve_iff _ _ _).mp) h) (((truthy_iff _ _).mp) ht) ih_hr
    | if_else stack env st p t b v r h ht hr ih_hr => exact Eval.if_else stack env st p t b v r (((resolve_iff _ _ _).mp) h) (((truthy_iff _ _).mp) ht) ih_hr
    | if_empty stack env st p t v h ht => exact Eval.if_empty stack env st p t v (((resolve_iff _ _ _).mp) h) (((truthy_iff _ _).mp) ht)
    | unless_unresolved stack env st p body e h => exact Eval.unless_unresolved stack env st p body e (((resolve_iff _ _ _).mp) h)
    | unless_skip stack env st p body v h ht => exact Eval.unless_skip stack env st p body v (((resolve_iff _ _ _).mp) h) (((truthy_iff _ _).mp) ht)
    | unless_body stack env st p body v r h ht hr ih_hr => exact Eval.unless_body stack env st p body v r (((resolve_iff _ _ _).mp) h) (((truthy_iff _ _).mp) ht) ih_hr
    | each_unresolved stack env st p name body e h => exact Eval.each_unresolved stack env st p name body e (((resolve_iff _ _ _).mp) h)
    | each_not_array stack env st p name body v h hv => exact Eval.each_not_array stack env st p name body v (((resolve_iff _ _ _).mp) h) hv
    | each_items stack env st p name body items r h hr ih_hr => exact Eval.each_items stack env st p name body items r (((resolve_iff _ _ _).mp) h) ih_hr
    | include_cycle stack env st name args hc => exact Eval.include_cycle stack env st name args hc
    | include_missing stack env st name args hc hl => exact Eval.include_missing stack env st name args hc (((lookup_iff _ _ _).mp) hl)
    | include_syntax stack env st name args src hc hl hn => exact Eval.include_syntax stack env st name args src hc (((lookup_iff _ _ _).mp) hl) (nloads_f hn)
    | include_context stack env st name args src body hc hl hb hk => exact Eval.include_context stack env st name args src body hc (((lookup_iff _ _ _).mp) hl) (((loadsI_iff _ _).mp) hb) hk
    | include_args_error stack env st name args src body e hc hl hb hk ha => exact Eval.include_args_error stack env st name args src body e hc (((lookup_iff _ _ _).mp) hl) (((loadsI_iff _ _).mp) hb) hk (((args_iff _ _ _).mp) ha)
    | include_ok stack env st name args src body bound r hc hl hb hk ha hr ih_hr => exact Eval.include_ok stack env st name args src body bound r hc (((lookup_iff _ _ _).mp) hl) (((loadsI_iff _ _).mp) hb) hk (((args_iff _ _ _).mp) ha) ih_hr
    | nodes_nil stack env st => exact Eval.nodes_nil stack env st
    | nodes_cons_ok stack env st n ns a b h1 h2 ih_h1 ih_h2 => exact Eval.nodes_cons_ok stack env st n ns a b ih_h1 ih_h2
    | nodes_cons_head_error stack env st n ns e h ih_h => exact Eval.nodes_cons_head_error stack env st n ns e ih_h
    | nodes_cons_tail_error stack env st n ns a e h1 h2 ih_h1 ih_h2 => exact Eval.nodes_cons_tail_error stack env st n ns a e ih_h1 ih_h2
    | each_nil stack env st name body => exact Eval.each_nil stack env st name body
    | each_shadow stack env st name body it its hb => exact Eval.each_shadow stack env st name body it its (((binds_iff _ _).mp) hb)
    | each_cons_ok stack env st name body it its a b hb h1 h2 ih_h1 ih_h2 => exact Eval.each_cons_ok stack env st name body it its a b (binds_false_f hb) ih_h1 ih_h2
    | each_cons_head_error stack env st name body it its e hb h1 ih_h1 => exact Eval.each_cons_head_error stack env st name body it its e (binds_false_f hb) ih_h1
    | each_cons_tail_error stack env st name body it its a e hb h1 h2 ih_h1 ih_h2 => exact Eval.each_cons_tail_error stack env st name body it its a e (binds_false_f hb) ih_h1 ih_h2

theorem eval_backward {ps : List (String × String)} {stack : List String} {env : Env} {st : Html} {j : Judge}
    {r : Except Error String} (h : Eval P ps stack env st j r) : EvalF P ps stack env st j r := by
  induction h with
    | text stack env st s => exact EvalF.text stack env st s
    | var_unresolved stack env st p m e h => exact EvalF.var_unresolved stack env st p m e (((resolve_iff _ _ _).mpr) h)
    | var_ok stack env st p m v s h hs t he hp hc => (have := (escape_iff s t).mpr he; subst this; exact EvalF.var_ok stack env st p m v s (((resolve_iff _ _ _).mpr) h) (((stringifyWith_iff _ _ _).mpr) hs) hp hc)
    | var_context stack env st p m v s h hs hc => exact EvalF.var_context stack env st p m v s (((resolve_iff _ _ _).mpr) h) (((stringifyWith_iff _ _ _).mpr) hs) hc
    | var_stringify_error stack env st p m v e h hs => exact EvalF.var_stringify_error stack env st p m v e (((resolve_iff _ _ _).mpr) h) (((stringifyWith_iff _ _ _).mpr) hs)
    | unsecure_unresolved stack env st p e h => exact EvalF.unsecure_unresolved stack env st p e (((resolve_iff _ _ _).mpr) h)
    | unsecure_ok stack env st p v s h hs => exact EvalF.unsecure_ok stack env st p v s (((resolve_iff _ _ _).mpr) h) (((stringify_iff _ _).mpr) hs)
    | unsecure_stringify_error stack env st p v e h hs => exact EvalF.unsecure_stringify_error stack env st p v e (((resolve_iff _ _ _).mpr) h) (((stringify_iff _ _).mpr) hs)
    | if_unresolved stack env st p t b e h => exact EvalF.if_unresolved stack env st p t b e (((resolve_iff _ _ _).mpr) h)
    | if_then stack env st p t b v r h ht hr ih_hr => exact EvalF.if_then stack env st p t b v r (((resolve_iff _ _ _).mpr) h) (((truthy_iff _ _).mpr) ht) ih_hr
    | if_else stack env st p t b v r h ht hr ih_hr => exact EvalF.if_else stack env st p t b v r (((resolve_iff _ _ _).mpr) h) (((truthy_iff _ _).mpr) ht) ih_hr
    | if_empty stack env st p t v h ht => exact EvalF.if_empty stack env st p t v (((resolve_iff _ _ _).mpr) h) (((truthy_iff _ _).mpr) ht)
    | unless_unresolved stack env st p body e h => exact EvalF.unless_unresolved stack env st p body e (((resolve_iff _ _ _).mpr) h)
    | unless_skip stack env st p body v h ht => exact EvalF.unless_skip stack env st p body v (((resolve_iff _ _ _).mpr) h) (((truthy_iff _ _).mpr) ht)
    | unless_body stack env st p body v r h ht hr ih_hr => exact EvalF.unless_body stack env st p body v r (((resolve_iff _ _ _).mpr) h) (((truthy_iff _ _).mpr) ht) ih_hr
    | each_unresolved stack env st p name body e h => exact EvalF.each_unresolved stack env st p name body e (((resolve_iff _ _ _).mpr) h)
    | each_not_array stack env st p name body v h hv => exact EvalF.each_not_array stack env st p name body v (((resolve_iff _ _ _).mpr) h) hv
    | each_items stack env st p name body items r h hr ih_hr => exact EvalF.each_items stack env st p name body items r (((resolve_iff _ _ _).mpr) h) ih_hr
    | include_cycle stack env st name args hc => exact EvalF.include_cycle stack env st name args hc
    | include_missing stack env st name args hc hl => exact EvalF.include_missing stack env st name args hc (((lookup_iff _ _ _).mpr) hl)
    | include_syntax stack env st name args src hc hl hn => exact EvalF.include_syntax stack env st name args src hc (((lookup_iff _ _ _).mpr) hl) (nloads_b hn)
    | include_context stack env st name args src body hc hl hb hk => exact EvalF.include_context stack env st name args src body hc (((lookup_iff _ _ _).mpr) hl) (((loadsI_iff _ _).mpr) hb) hk
    | include_args_error stack env st name args src body e hc hl hb hk ha => exact EvalF.include_args_error stack env st name args src body e hc (((lookup_iff _ _ _).mpr) hl) (((loadsI_iff _ _).mpr) hb) hk (((args_iff _ _ _).mpr) ha)
    | include_ok stack env st name args src body bound r hc hl hb hk ha hr ih_hr => exact EvalF.include_ok stack env st name args src body bound r hc (((lookup_iff _ _ _).mpr) hl) (((loadsI_iff _ _).mpr) hb) hk (((args_iff _ _ _).mpr) ha) ih_hr
    | nodes_nil stack env st => exact EvalF.nodes_nil stack env st
    | nodes_cons_ok stack env st n ns a b h1 h2 ih_h1 ih_h2 => exact EvalF.nodes_cons_ok stack env st n ns a b ih_h1 ih_h2
    | nodes_cons_head_error stack env st n ns e h ih_h => exact EvalF.nodes_cons_head_error stack env st n ns e ih_h
    | nodes_cons_tail_error stack env st n ns a e h1 h2 ih_h1 ih_h2 => exact EvalF.nodes_cons_tail_error stack env st n ns a e ih_h1 ih_h2
    | each_nil stack env st name body => exact EvalF.each_nil stack env st name body
    | each_shadow stack env st name body it its hb => exact EvalF.each_shadow stack env st name body it its (((binds_iff _ _).mpr) hb)
    | each_cons_ok stack env st name body it its a b hb h1 h2 ih_h1 ih_h2 => exact EvalF.each_cons_ok stack env st name body it its a b (binds_false_b hb) ih_h1 ih_h2
    | each_cons_head_error stack env st name body it its e hb h1 ih_h1 => exact EvalF.each_cons_head_error stack env st name body it its e (binds_false_b hb) ih_h1
    | each_cons_tail_error stack env st name body it its a e hb h1 h2 ih_h1 ih_h2 => exact EvalF.each_cons_tail_error stack env st name body it its a e (binds_false_b hb) ih_h1 ih_h2

theorem eval_iff (ps : List (String × String)) (stack : List String) (env : Env) (st : Html)
    (j : Judge) (r : Except Error String) : EvalF P ps stack env st j r ↔ Eval P ps stack env st j r :=
  ⟨eval_forward, eval_backward⟩

theorem renderSpecI_iff (src : String) (data : Value) (ps : List (String × String)) (o : Outcome) :
    RenderSpecF P src data ps o ↔ RenderSpec P src data ps o := by
  constructor
  · intro h
    cases h with
    | reject hn => exact RenderSpec.reject (nloads_f hn)
    | context nodes hl hk => exact RenderSpec.context nodes ((loadsI_iff _ _).mp hl) hk
    | bad_data nodes hl hk hd =>
      refine RenderSpec.bad_data nodes ((loadsI_iff _ _).mp hl) hk ?_
      intro hr; have := (validRoot_iff data).mpr hr; rw [hd] at this; cases this
    | run nodes kvs r hl hk hd hv he =>
      exact RenderSpec.run nodes kvs r ((loadsI_iff _ _).mp hl) hk hd ((validRoot_iff _).mp hv)
        (eval_forward he)
  · intro h
    cases h with
    | reject hn => exact RenderSpecF.reject (nloads_b hn)
    | context nodes hl hk => exact RenderSpecF.context nodes ((loadsI_iff _ _).mpr hl) hk
    | bad_data nodes hl hk hd =>
      refine RenderSpecF.bad_data nodes ((loadsI_iff _ _).mpr hl) hk ?_
      cases hv : data.validRoot with
      | false => rfl
      | true => exact absurd ((validRoot_iff data).mp hv) hd
    | run nodes kvs r hl hk hd hv he =>
      exact RenderSpecF.run nodes kvs r ((loadsI_iff _ _).mpr hl) hk hd ((validRoot_iff _).mpr hv)
        (eval_backward he)

/-- 実装の `render` は、実装の関数を一つも使わない参照仕様と、ちょうど一致する。 -/
theorem render_iff_I (src : String) (data : Value) (ps : List (String × String)) (P : Policy) (o : Outcome) :
    render src data ps P = o ↔ RenderSpec P src data ps o :=
  (render_iff src data ps P o).trans (renderSpecI_iff src data ps o)

/-! ### 独立した仕様の上の性質

`EvalF` の上で示した性質を、実装の関数を使わない `Eval`、`RenderSpec` の上の定理としても述べる
（`eval_backward` で `EvalF` に直して、既存の定理を使う）。これらの定理の前提と結論には、
実装の関数が現れない（`isSpecial`、`PartialsSafe`、`Seg` などは、データの形やテキストの列についての
述語である）。 -/

/-- `render` の独立した参照仕様は、決定的である。 -/
theorem renderSpecI_deterministic {src : String} {data : Value} {ps : List (String × String)}
    {o1 o2 : Outcome} (h1 : RenderSpec P src data ps o1) (h2 : RenderSpec P src data ps o2) :
    o1 = o2 :=
  renderSpec_deterministic ((renderSpecI_iff _ _ _ _).mpr h1) ((renderSpecI_iff _ _ _ _).mpr h2)

theorem renderSpecI_total (src : String) (data : Value) (ps : List (String × String)) :
    ∃ o, RenderSpec P src data ps o :=
  ⟨render src data ps P, (render_iff_I src data ps P _).mp rfl⟩

theorem evalI_deterministic {ps : List (String × String)} {stack : List String} {env : Env}
    {st : Html} {nodes : List Node} {r1 r2 : Except Error String}
    (h1 : Eval P ps stack env st (.nodes nodes) r1) (h2 : Eval P ps stack env st (.nodes nodes) r2) :
    r1 = r2 :=
  evalNodes_deterministic (eval_backward h1) (eval_backward h2)

/-- エスケープの安全性（`xss_safe`）：`unsecure` を使わなければ、出力に現れる特殊文字は、
テンプレートかパーシャルのテキストに書かれたものである。 -/
theorem xssI_safe (ps : List (String × String)) (hps : PartialsSafe ps)
    {stack : List String} {env : Env} {st : Html} {j : Judge} {r : Except Error String}
    (h : Eval P ps stack env st j r) :
    JSafe j → ∀ out, r = .ok out → ∀ c ∈ out.toList, isSpecial c = true →
      c ∈ JChars j ∨ PartialChars ps c :=
  xss_safe ps hps (eval_backward h)

/-- 出力の出自（`output_provenance`）。 -/
theorem provenanceI (ps : List (String × String))
    {stack : List String} {env : Env} {st : Html} {j : Judge} {r : Except Error String}
    (h : Eval P ps stack env st j r) :
    ∀ out, r = .ok out → ∃ segs : List Seg, out = String.join (segs.map Seg.out) ∧
      ∀ seg ∈ segs, SegOk ps j seg :=
  output_provenance ps (eval_backward h)

theorem provenanceI_safe (ps : List (String × String)) (hps : PartialsSafe ps)
    {stack : List String} {env : Env} {st : Html} {j : Judge} {r : Except Error String}
    (h : Eval P ps stack env st j r) (hj : JSafe j) (out : String) (hr : r = .ok out) :
    ∃ segs : List Seg, out = String.join (segs.map Seg.out) ∧
      ∀ seg ∈ segs, (∃ s, seg = .text s ∧ (s ∈ JTexts j ∨ PartialText ps s)) ∨ ∃ s, seg = .esc s :=
  output_provenance_safe ps hps (eval_backward h) hj out hr

end Natsuzora
