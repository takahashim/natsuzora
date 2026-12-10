import Natsuzora.PrimSpec
import Natsuzora.SemanticsProperties

/-! 評価の参照仕様を、実装の関数に頼らない形に書き直したもの（`spec/formal.md` の独立性の節）。

`Semantics.lean` の `Eval` は、名前解決、文字列化、エスケープ、真偽判定、重なりの検査、パーシャルの
探索、引数の評価に、実装の関数（`Env.resolve`、`stringifyWith`、`escape` など）を使っていた。
この `EvalI` は、それらをすべて `PrimSpec.lean` の関係（`spec.md` の表を、そのまま関係にしたもの）で
置き換え、さらに trim を `TrimSpec.lean` の `trimSpec`（2 つの走査）で書く。実装の関数を、参照仕様が
一つも使わないことの、対応する定理は `eval_iff`、`renderSpecI_iff`、`render_iff_I` である。 -/

namespace Natsuzora

/-- 1 つのトークンが、字句規則に合う（タグ本体の `-` の切り分けは `SplitSpec`）。 -/
def TokOkI : Tok → Prop
  | .text s => s.toList ≠ []
  | .tag l r inner =>
    NoClose (tagBody l r inner) ∧ SplitSpec (tagBody l r inner) l r inner ∧
    tagBody l r inner ≠ ['{']

def WFToksI : List Tok → Prop
  | [] => True
  | [t] => TokOkI t
  | t1 :: t2 :: r => TokOkI t1 ∧ ¬(t1.isText = true ∧ t2.isText = true) ∧ WFToksI (t2 :: r)

theorem tokOkI_iff (t : Tok) : TokOk t ↔ TokOkI t := by
  cases t with
  | text s => rfl
  | tag l r inner =>
    simp only [TokOk, TokOkI, splitTrim_iff]

theorem wfToksI_iff : ∀ ts : List Tok, WFToks ts ↔ WFToksI ts
  | [] => Iff.rfl
  | [t] => tokOkI_iff t
  | t1 :: t2 :: r => by
    unfold WFToks WFToksI
    rw [tokOkI_iff t1, wfToksI_iff (t2 :: r)]

/-- 項目の列として読める（trim は、`trimSpec` で）。 -/
def LoadsI (src : String) (nodes : List Node) : Prop :=
  ∃ toks : List Tok, WFToksI toks ∧ unlex toks = src.toList ∧ Derives (trimSpec toks) nodes

theorem loadsI_iff (src : String) (nodes : List Node) : Loads src nodes ↔ LoadsI src nodes := by
  rw [loads_iff_trimSpec]
  unfold LoadsI
  constructor
  · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, (wfToksI_iff t).mp h1, h2, h3⟩
  · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, (wfToksI_iff t).mpr h1, h2, h3⟩

theorem binds_false_f {env : Env} {name : String} (h : env.binds name = false) :
    ¬ BindsSpec env name := fun hb => by
  have := (binds_iff env name).mpr hb; rw [h] at this; cases this

theorem binds_false_b {env : Env} {name : String} (h : ¬ BindsSpec env name) :
    env.binds name = false := by
  cases hb : env.binds name with
  | false => rfl
  | true => exact absurd ((binds_iff env name).mp hb) h

theorem nloads_f {src : String} (h : ¬ ∃ body, Loads src body) : ¬ ∃ body, LoadsI src body :=
  fun ⟨b, hb⟩ => h ⟨b, (loadsI_iff _ _).mpr hb⟩

theorem nloads_b {src : String} (h : ¬ ∃ body, LoadsI src body) : ¬ ∃ body, Loads src body :=
  fun ⟨b, hb⟩ => h ⟨b, (loadsI_iff _ _).mp hb⟩

inductive EvalI (ps : List (String × String)) :
    List String → Env → Judge → Except Error String → Prop where
  | text (stack : List String) (env : Env) (s : String) :
      EvalI ps stack env (.node (.text s)) (.ok s)
  | var_unresolved (stack : List String) (env : Env) (p : Path) (m : Modifier) (e : Error) (h : ResolveSpec env p (.error e)) :
      EvalI ps stack env (.node (.var p m)) (.error e)
  | var_ok (stack : List String) (env : Env) (p : Path) (m : Modifier) (v : Value) (s : String) (h : ResolveSpec env p (.ok v)) (hs : StringifySpec m v (.ok s)) (t : String) (he : EscapeSpec s t) :
      EvalI ps stack env (.node (.var p m)) (.ok t)
  | var_stringify_error (stack : List String) (env : Env) (p : Path) (m : Modifier) (v : Value) (e : Error) (h : ResolveSpec env p (.ok v)) (hs : StringifySpec m v (.error e)) :
      EvalI ps stack env (.node (.var p m)) (.error e)
  | unsecure_unresolved (stack : List String) (env : Env) (p : Path) (e : Error) (h : ResolveSpec env p (.error e)) :
      EvalI ps stack env (.node (.unsecure p)) (.error e)
  | unsecure_ok (stack : List String) (env : Env) (p : Path) (v : Value) (s : String) (h : ResolveSpec env p (.ok v)) (hs : PlainSpec v (.ok s)) :
      EvalI ps stack env (.node (.unsecure p)) (.ok s)
  | unsecure_stringify_error (stack : List String) (env : Env) (p : Path) (v : Value) (e : Error) (h : ResolveSpec env p (.ok v)) (hs : PlainSpec v (.error e)) :
      EvalI ps stack env (.node (.unsecure p)) (.error e)
  | if_unresolved (stack : List String) (env : Env) (p : Path) (t : List Node) (b : Option (List Node)) (e : Error) (h : ResolveSpec env p (.error e)) :
      EvalI ps stack env (.node (.ifN p t b)) (.error e)
  | if_then (stack : List String) (env : Env) (p : Path) (t : List Node) (b : Option (List Node)) (v : Value) (r : Except Error String) (h : ResolveSpec env p (.ok v)) (ht : TruthySpec v true) (hr : EvalI ps stack env (.nodes t) r) :
      EvalI ps stack env (.node (.ifN p t b)) r
  | if_else (stack : List String) (env : Env) (p : Path) (t b : List Node) (v : Value) (r : Except Error String) (h : ResolveSpec env p (.ok v)) (ht : TruthySpec v false) (hr : EvalI ps stack env (.nodes b) r) :
      EvalI ps stack env (.node (.ifN p t (some b))) r
  | if_empty (stack : List String) (env : Env) (p : Path) (t : List Node) (v : Value) (h : ResolveSpec env p (.ok v)) (ht : TruthySpec v false) :
      EvalI ps stack env (.node (.ifN p t none)) (.ok "")
  | unless_unresolved (stack : List String) (env : Env) (p : Path) (body : List Node) (e : Error) (h : ResolveSpec env p (.error e)) :
      EvalI ps stack env (.node (.unlessN p body)) (.error e)
  | unless_skip (stack : List String) (env : Env) (p : Path) (body : List Node) (v : Value) (h : ResolveSpec env p (.ok v)) (ht : TruthySpec v true) :
      EvalI ps stack env (.node (.unlessN p body)) (.ok "")
  | unless_body (stack : List String) (env : Env) (p : Path) (body : List Node) (v : Value) (r : Except Error String) (h : ResolveSpec env p (.ok v)) (ht : TruthySpec v false) (hr : EvalI ps stack env (.nodes body) r) :
      EvalI ps stack env (.node (.unlessN p body)) r
  | each_unresolved (stack : List String) (env : Env) (p : Path) (name : String) (body : List Node) (e : Error) (h : ResolveSpec env p (.error e)) :
      EvalI ps stack env (.node (.eachN p name body)) (.error e)
  | each_not_array (stack : List String) (env : Env) (p : Path) (name : String) (body : List Node) (v : Value) (h : ResolveSpec env p (.ok v)) (hv : ∀ xs, v ≠ .arr xs) :
      EvalI ps stack env (.node (.eachN p name body)) (.error .type)
  | each_items (stack : List String) (env : Env) (p : Path) (name : String) (body : List Node) (items : List Value) (r : Except Error String) (h : ResolveSpec env p (.ok (.arr items))) (hr : EvalI ps stack env (.each name body items) r) :
      EvalI ps stack env (.node (.eachN p name body)) r
  | include_cycle (stack : List String) (env : Env) (name : String) (args : List (String × Path)) (hc : name ∈ stack) :
      EvalI ps stack env (.node (.includeN name args)) (.error .include)
  | include_missing (stack : List String) (env : Env) (name : String) (args : List (String × Path)) (hc : name ∉ stack) (hl : Find name ps (none)) :
      EvalI ps stack env (.node (.includeN name args)) (.error .include)
  | include_syntax (stack : List String) (env : Env) (name : String) (args : List (String × Path)) (src : String) (hc : name ∉ stack) (hl : Find name ps (some src)) (hn : ¬ ∃ body, LoadsI src body) :
      EvalI ps stack env (.node (.includeN name args)) (.error .parse)
  | include_args_error (stack : List String) (env : Env) (name : String) (args : List (String × Path)) (src : String) (body : List Node) (e : Error) (hc : name ∉ stack) (hl : Find name ps (some src)) (hb : LoadsI src body) (ha : ArgsSpec env args (.error e)) :
      EvalI ps stack env (.node (.includeN name args)) (.error e)
  | include_ok (stack : List String) (env : Env) (name : String) (args : List (String × Path)) (src : String) (body : List Node) (bound : List (String × Value)) (r : Except Error String) (hc : name ∉ stack) (hl : Find name ps (some src)) (hb : LoadsI src body) (ha : ArgsSpec env args (.ok bound)) (hr : EvalI ps (name :: stack) { env with scopes := bound :: env.scopes } (.nodes body) r) :
      EvalI ps stack env (.node (.includeN name args)) r
  | nodes_nil (stack : List String) (env : Env) :
      EvalI ps stack env (.nodes []) (.ok "")
  | nodes_cons_ok (stack : List String) (env : Env) (n : Node) (ns : List Node) (a b : String) (h1 : EvalI ps stack env (.node n) (.ok a)) (h2 : EvalI ps stack env (.nodes ns) (.ok b)) :
      EvalI ps stack env (.nodes (n :: ns)) (.ok (a ++ b))
  | nodes_cons_head_error (stack : List String) (env : Env) (n : Node) (ns : List Node) (e : Error) (h : EvalI ps stack env (.node n) (.error e)) :
      EvalI ps stack env (.nodes (n :: ns)) (.error e)
  | nodes_cons_tail_error (stack : List String) (env : Env) (n : Node) (ns : List Node) (a : String) (e : Error) (h1 : EvalI ps stack env (.node n) (.ok a)) (h2 : EvalI ps stack env (.nodes ns) (.error e)) :
      EvalI ps stack env (.nodes (n :: ns)) (.error e)
  | each_nil (stack : List String) (env : Env) (name : String) (body : List Node) :
      EvalI ps stack env (.each name body []) (.ok "")
  | each_shadow (stack : List String) (env : Env) (name : String) (body : List Node) (it : Value) (its : List Value) (hb : BindsSpec env name) :
      EvalI ps stack env (.each name body (it :: its)) (.error .shadowing)
  | each_cons_ok (stack : List String) (env : Env) (name : String) (body : List Node) (it : Value) (its : List Value) (a b : String) (hb : ¬ BindsSpec env name) (h1 : EvalI ps stack { env with scopes := [(name, it)] :: env.scopes } (.nodes body) (.ok a)) (h2 : EvalI ps stack env (.each name body its) (.ok b)) :
      EvalI ps stack env (.each name body (it :: its)) (.ok (a ++ b))
  | each_cons_head_error (stack : List String) (env : Env) (name : String) (body : List Node) (it : Value) (its : List Value) (e : Error) (hb : ¬ BindsSpec env name) (h1 : EvalI ps stack { env with scopes := [(name, it)] :: env.scopes } (.nodes body) (.error e)) :
      EvalI ps stack env (.each name body (it :: its)) (.error e)
  | each_cons_tail_error (stack : List String) (env : Env) (name : String) (body : List Node) (it : Value) (its : List Value) (a : String) (e : Error) (hb : ¬ BindsSpec env name) (h1 : EvalI ps stack { env with scopes := [(name, it)] :: env.scopes } (.nodes body) (.ok a)) (h2 : EvalI ps stack env (.each name body its) (.error e)) :
      EvalI ps stack env (.each name body (it :: its)) (.error e)

theorem eval_forward {ps : List (String × String)} {stack : List String} {env : Env} {j : Judge}
    {r : Except Error String} (h : Eval ps stack env j r) : EvalI ps stack env j r := by
  induction h with
    | text stack env s => exact EvalI.text stack env s
    | var_unresolved stack env p m e h => exact EvalI.var_unresolved stack env p m e (((resolve_iff _ _ _).mp) h)
    | var_ok stack env p m v s h hs => exact EvalI.var_ok stack env p m v s (((resolve_iff _ _ _).mp) h) (((stringifyWith_iff _ _ _).mp) hs) _ ((escape_iff s _).mp rfl)
    | var_stringify_error stack env p m v e h hs => exact EvalI.var_stringify_error stack env p m v e (((resolve_iff _ _ _).mp) h) (((stringifyWith_iff _ _ _).mp) hs)
    | unsecure_unresolved stack env p e h => exact EvalI.unsecure_unresolved stack env p e (((resolve_iff _ _ _).mp) h)
    | unsecure_ok stack env p v s h hs => exact EvalI.unsecure_ok stack env p v s (((resolve_iff _ _ _).mp) h) (((stringify_iff _ _).mp) hs)
    | unsecure_stringify_error stack env p v e h hs => exact EvalI.unsecure_stringify_error stack env p v e (((resolve_iff _ _ _).mp) h) (((stringify_iff _ _).mp) hs)
    | if_unresolved stack env p t b e h => exact EvalI.if_unresolved stack env p t b e (((resolve_iff _ _ _).mp) h)
    | if_then stack env p t b v r h ht hr ih_hr => exact EvalI.if_then stack env p t b v r (((resolve_iff _ _ _).mp) h) (((truthy_iff _ _).mp) ht) ih_hr
    | if_else stack env p t b v r h ht hr ih_hr => exact EvalI.if_else stack env p t b v r (((resolve_iff _ _ _).mp) h) (((truthy_iff _ _).mp) ht) ih_hr
    | if_empty stack env p t v h ht => exact EvalI.if_empty stack env p t v (((resolve_iff _ _ _).mp) h) (((truthy_iff _ _).mp) ht)
    | unless_unresolved stack env p body e h => exact EvalI.unless_unresolved stack env p body e (((resolve_iff _ _ _).mp) h)
    | unless_skip stack env p body v h ht => exact EvalI.unless_skip stack env p body v (((resolve_iff _ _ _).mp) h) (((truthy_iff _ _).mp) ht)
    | unless_body stack env p body v r h ht hr ih_hr => exact EvalI.unless_body stack env p body v r (((resolve_iff _ _ _).mp) h) (((truthy_iff _ _).mp) ht) ih_hr
    | each_unresolved stack env p name body e h => exact EvalI.each_unresolved stack env p name body e (((resolve_iff _ _ _).mp) h)
    | each_not_array stack env p name body v h hv => exact EvalI.each_not_array stack env p name body v (((resolve_iff _ _ _).mp) h) hv
    | each_items stack env p name body items r h hr ih_hr => exact EvalI.each_items stack env p name body items r (((resolve_iff _ _ _).mp) h) ih_hr
    | include_cycle stack env name args hc => exact EvalI.include_cycle stack env name args hc
    | include_missing stack env name args hc hl => exact EvalI.include_missing stack env name args hc (((lookup_iff _ _ _).mp) hl)
    | include_syntax stack env name args src hc hl hn => exact EvalI.include_syntax stack env name args src hc (((lookup_iff _ _ _).mp) hl) (nloads_f hn)
    | include_args_error stack env name args src body e hc hl hb ha => exact EvalI.include_args_error stack env name args src body e hc (((lookup_iff _ _ _).mp) hl) (((loadsI_iff _ _).mp) hb) (((args_iff _ _ _).mp) ha)
    | include_ok stack env name args src body bound r hc hl hb ha hr ih_hr => exact EvalI.include_ok stack env name args src body bound r hc (((lookup_iff _ _ _).mp) hl) (((loadsI_iff _ _).mp) hb) (((args_iff _ _ _).mp) ha) ih_hr
    | nodes_nil stack env => exact EvalI.nodes_nil stack env
    | nodes_cons_ok stack env n ns a b h1 h2 ih_h1 ih_h2 => exact EvalI.nodes_cons_ok stack env n ns a b ih_h1 ih_h2
    | nodes_cons_head_error stack env n ns e h ih_h => exact EvalI.nodes_cons_head_error stack env n ns e ih_h
    | nodes_cons_tail_error stack env n ns a e h1 h2 ih_h1 ih_h2 => exact EvalI.nodes_cons_tail_error stack env n ns a e ih_h1 ih_h2
    | each_nil stack env name body => exact EvalI.each_nil stack env name body
    | each_shadow stack env name body it its hb => exact EvalI.each_shadow stack env name body it its (((binds_iff _ _).mp) hb)
    | each_cons_ok stack env name body it its a b hb h1 h2 ih_h1 ih_h2 => exact EvalI.each_cons_ok stack env name body it its a b (binds_false_f hb) ih_h1 ih_h2
    | each_cons_head_error stack env name body it its e hb h1 ih_h1 => exact EvalI.each_cons_head_error stack env name body it its e (binds_false_f hb) ih_h1
    | each_cons_tail_error stack env name body it its a e hb h1 h2 ih_h1 ih_h2 => exact EvalI.each_cons_tail_error stack env name body it its a e (binds_false_f hb) ih_h1 ih_h2

theorem eval_backward {ps : List (String × String)} {stack : List String} {env : Env} {j : Judge}
    {r : Except Error String} (h : EvalI ps stack env j r) : Eval ps stack env j r := by
  induction h with
    | text stack env s => exact Eval.text stack env s
    | var_unresolved stack env p m e h => exact Eval.var_unresolved stack env p m e (((resolve_iff _ _ _).mpr) h)
    | var_ok stack env p m v s h hs t he => (have := (escape_iff s t).mpr he; subst this; exact Eval.var_ok stack env p m v s (((resolve_iff _ _ _).mpr) h) (((stringifyWith_iff _ _ _).mpr) hs))
    | var_stringify_error stack env p m v e h hs => exact Eval.var_stringify_error stack env p m v e (((resolve_iff _ _ _).mpr) h) (((stringifyWith_iff _ _ _).mpr) hs)
    | unsecure_unresolved stack env p e h => exact Eval.unsecure_unresolved stack env p e (((resolve_iff _ _ _).mpr) h)
    | unsecure_ok stack env p v s h hs => exact Eval.unsecure_ok stack env p v s (((resolve_iff _ _ _).mpr) h) (((stringify_iff _ _).mpr) hs)
    | unsecure_stringify_error stack env p v e h hs => exact Eval.unsecure_stringify_error stack env p v e (((resolve_iff _ _ _).mpr) h) (((stringify_iff _ _).mpr) hs)
    | if_unresolved stack env p t b e h => exact Eval.if_unresolved stack env p t b e (((resolve_iff _ _ _).mpr) h)
    | if_then stack env p t b v r h ht hr ih_hr => exact Eval.if_then stack env p t b v r (((resolve_iff _ _ _).mpr) h) (((truthy_iff _ _).mpr) ht) ih_hr
    | if_else stack env p t b v r h ht hr ih_hr => exact Eval.if_else stack env p t b v r (((resolve_iff _ _ _).mpr) h) (((truthy_iff _ _).mpr) ht) ih_hr
    | if_empty stack env p t v h ht => exact Eval.if_empty stack env p t v (((resolve_iff _ _ _).mpr) h) (((truthy_iff _ _).mpr) ht)
    | unless_unresolved stack env p body e h => exact Eval.unless_unresolved stack env p body e (((resolve_iff _ _ _).mpr) h)
    | unless_skip stack env p body v h ht => exact Eval.unless_skip stack env p body v (((resolve_iff _ _ _).mpr) h) (((truthy_iff _ _).mpr) ht)
    | unless_body stack env p body v r h ht hr ih_hr => exact Eval.unless_body stack env p body v r (((resolve_iff _ _ _).mpr) h) (((truthy_iff _ _).mpr) ht) ih_hr
    | each_unresolved stack env p name body e h => exact Eval.each_unresolved stack env p name body e (((resolve_iff _ _ _).mpr) h)
    | each_not_array stack env p name body v h hv => exact Eval.each_not_array stack env p name body v (((resolve_iff _ _ _).mpr) h) hv
    | each_items stack env p name body items r h hr ih_hr => exact Eval.each_items stack env p name body items r (((resolve_iff _ _ _).mpr) h) ih_hr
    | include_cycle stack env name args hc => exact Eval.include_cycle stack env name args hc
    | include_missing stack env name args hc hl => exact Eval.include_missing stack env name args hc (((lookup_iff _ _ _).mpr) hl)
    | include_syntax stack env name args src hc hl hn => exact Eval.include_syntax stack env name args src hc (((lookup_iff _ _ _).mpr) hl) (nloads_b hn)
    | include_args_error stack env name args src body e hc hl hb ha => exact Eval.include_args_error stack env name args src body e hc (((lookup_iff _ _ _).mpr) hl) (((loadsI_iff _ _).mpr) hb) (((args_iff _ _ _).mpr) ha)
    | include_ok stack env name args src body bound r hc hl hb ha hr ih_hr => exact Eval.include_ok stack env name args src body bound r hc (((lookup_iff _ _ _).mpr) hl) (((loadsI_iff _ _).mpr) hb) (((args_iff _ _ _).mpr) ha) ih_hr
    | nodes_nil stack env => exact Eval.nodes_nil stack env
    | nodes_cons_ok stack env n ns a b h1 h2 ih_h1 ih_h2 => exact Eval.nodes_cons_ok stack env n ns a b ih_h1 ih_h2
    | nodes_cons_head_error stack env n ns e h ih_h => exact Eval.nodes_cons_head_error stack env n ns e ih_h
    | nodes_cons_tail_error stack env n ns a e h1 h2 ih_h1 ih_h2 => exact Eval.nodes_cons_tail_error stack env n ns a e ih_h1 ih_h2
    | each_nil stack env name body => exact Eval.each_nil stack env name body
    | each_shadow stack env name body it its hb => exact Eval.each_shadow stack env name body it its (((binds_iff _ _).mpr) hb)
    | each_cons_ok stack env name body it its a b hb h1 h2 ih_h1 ih_h2 => exact Eval.each_cons_ok stack env name body it its a b (binds_false_b hb) ih_h1 ih_h2
    | each_cons_head_error stack env name body it its e hb h1 ih_h1 => exact Eval.each_cons_head_error stack env name body it its e (binds_false_b hb) ih_h1
    | each_cons_tail_error stack env name body it its a e hb h1 h2 ih_h1 ih_h2 => exact Eval.each_cons_tail_error stack env name body it its a e (binds_false_b hb) ih_h1 ih_h2

theorem eval_iff (ps : List (String × String)) (stack : List String) (env : Env) (j : Judge)
    (r : Except Error String) : Eval ps stack env j r ↔ EvalI ps stack env j r :=
  ⟨eval_forward, eval_backward⟩

/-- `render` の参照仕様（実装の関数を使わない形）。 -/
inductive RenderSpecI (src : String) (data : Value) (ps : List (String × String)) :
    Outcome → Prop where
  | reject (h : ¬ ∃ nodes, LoadsI src nodes) : RenderSpecI src data ps (.error .parse)
  | bad_data (nodes : List Node) (hl : LoadsI src nodes) (hd : ¬ RootOk data) :
      RenderSpecI src data ps (.error .type)
  | run (nodes : List Node) (kvs : List (String × Value)) (r : Except Error String)
      (hl : LoadsI src nodes) (hd : data = .obj kvs) (hv : RootOk data)
      (he : EvalI ps [] { root := kvs } (.nodes nodes) r) :
      RenderSpecI src data ps (toOutcome r)

theorem renderSpecI_iff (src : String) (data : Value) (ps : List (String × String)) (o : Outcome) :
    RenderSpec src data ps o ↔ RenderSpecI src data ps o := by
  constructor
  · intro h
    cases h with
    | reject hn => exact RenderSpecI.reject (nloads_f hn)
    | bad_data nodes hl hd =>
      refine RenderSpecI.bad_data nodes ((loadsI_iff _ _).mp hl) ?_
      intro hr; have := (validRoot_iff data).mpr hr; rw [hd] at this; cases this
    | run nodes kvs r hl hd hv he =>
      exact RenderSpecI.run nodes kvs r ((loadsI_iff _ _).mp hl) hd ((validRoot_iff _).mp hv)
        (eval_forward he)
  · intro h
    cases h with
    | reject hn => exact RenderSpec.reject (nloads_b hn)
    | bad_data nodes hl hd =>
      refine RenderSpec.bad_data nodes ((loadsI_iff _ _).mpr hl) ?_
      cases hv : data.validRoot with
      | false => rfl
      | true => exact absurd ((validRoot_iff data).mp hv) hd
    | run nodes kvs r hl hd hv he =>
      exact RenderSpec.run nodes kvs r ((loadsI_iff _ _).mpr hl) hd ((validRoot_iff _).mpr hv)
        (eval_backward he)

/-- 実装の `render` は、実装の関数を一つも使わない参照仕様と、ちょうど一致する。 -/
theorem render_iff_I (src : String) (data : Value) (ps : List (String × String)) (o : Outcome) :
    render src data ps = o ↔ RenderSpecI src data ps o :=
  (render_iff src data ps o).trans (renderSpecI_iff src data ps o)

/-! ### 独立した仕様の上の性質

`Eval` の上で示した性質を、実装の関数を使わない `EvalI`、`RenderSpecI` の上の定理としても述べる
（`eval_backward` で `Eval` に直して、既存の定理を使う）。これらの定理の前提と結論には、
実装の関数が現れない（`isSpecial`、`PartialsSafe`、`Seg` などは、データの形やテキストの列についての
述語である）。 -/

/-- `render` の独立した参照仕様は、決定的である。 -/
theorem renderSpecI_deterministic {src : String} {data : Value} {ps : List (String × String)}
    {o1 o2 : Outcome} (h1 : RenderSpecI src data ps o1) (h2 : RenderSpecI src data ps o2) :
    o1 = o2 :=
  renderSpec_deterministic ((renderSpecI_iff _ _ _ _).mpr h1) ((renderSpecI_iff _ _ _ _).mpr h2)

theorem renderSpecI_total (src : String) (data : Value) (ps : List (String × String)) :
    ∃ o, RenderSpecI src data ps o :=
  ⟨render src data ps, (render_iff_I src data ps _).mp rfl⟩

theorem evalI_deterministic {ps : List (String × String)} {stack : List String} {env : Env}
    {nodes : List Node} {r1 r2 : Except Error String}
    (h1 : EvalI ps stack env (.nodes nodes) r1) (h2 : EvalI ps stack env (.nodes nodes) r2) :
    r1 = r2 :=
  evalNodes_deterministic (eval_backward h1) (eval_backward h2)

/-- エスケープの安全性（`xss_safe`）：`unsecure` を使わなければ、出力に現れる特殊文字は、
テンプレートかパーシャルのテキストに書かれたものである。 -/
theorem xssI_safe (ps : List (String × String)) (hps : PartialsSafe ps)
    {stack : List String} {env : Env} {j : Judge} {r : Except Error String}
    (h : EvalI ps stack env j r) :
    JSafe j → ∀ out, r = .ok out → ∀ c ∈ out.toList, isSpecial c = true →
      c ∈ JChars j ∨ PartialChars ps c :=
  xss_safe ps hps (eval_backward h)

/-- 出力の出自（`output_provenance`）。 -/
theorem provenanceI (ps : List (String × String))
    {stack : List String} {env : Env} {j : Judge} {r : Except Error String}
    (h : EvalI ps stack env j r) :
    ∀ out, r = .ok out → ∃ segs : List Seg, out = String.join (segs.map Seg.out) ∧
      ∀ seg ∈ segs, SegOk ps j seg :=
  output_provenance ps (eval_backward h)

theorem provenanceI_safe (ps : List (String × String)) (hps : PartialsSafe ps)
    {stack : List String} {env : Env} {j : Judge} {r : Except Error String}
    (h : EvalI ps stack env j r) (hj : JSafe j) (out : String) (hr : r = .ok out) :
    ∃ segs : List Seg, out = String.join (segs.map Seg.out) ∧
      ∀ seg ∈ segs, (∃ s, seg = .text s ∧ (s ∈ JTexts j ∨ PartialText ps s)) ∨ ∃ s, seg = .esc s :=
  output_provenance_safe ps hps (eval_backward h) hj out hr

end Natsuzora
