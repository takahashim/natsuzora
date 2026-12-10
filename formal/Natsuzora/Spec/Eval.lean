import Natsuzora.Spec.Types
import Natsuzora.Spec.Lex
import Natsuzora.Spec.Trim
import Natsuzora.Spec.Grammar
import Natsuzora.Spec.Prim

/-! 評価の参照仕様（`spec.md` §3〜§6）。 -/

namespace Natsuzora

/-- 評価の対象：節点 1 つ、節点の列、`each` の反復のどれか。 -/
inductive Judge where
  | node (n : Node)
  | nodes (ns : List Node)
  /-- `each` の反復：反復変数の名前、本体、これから反復する値の列。 -/
  | each (name : String) (body : List Node) (items : List Value)

/-- 項目の列として読める：字句規則（`WFToksI`）に合うトークン列に分かれ、trim（`TrimRel`）のあとの項目の列が
文法（`Derives`）に合う。 -/
def LoadsI (src : String) (nodes : List Node) : Prop :=
  ∃ (toks : List Tok) (items : List Item),
    WFToksI toks ∧ unlex toks = src.toList ∧ TrimRel toks items ∧ Derives items nodes

/-- 評価の関係。`stack` は、呼び出し中の `include` の名前（§4.6.3）。結果は、出力の文字列か、エラー。 -/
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

end Natsuzora
