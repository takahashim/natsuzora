import Natsuzora.Spec.Types
import Natsuzora.Spec.Lex
import Natsuzora.Spec.Trim
import Natsuzora.Spec.Grammar
import Natsuzora.Spec.Prim
import Natsuzora.Spec.Html

/-! 評価の参照仕様（`spec.md` §3〜§6）。 -/

namespace Natsuzora

/-- 評価の対象：節点 1 つ、節点の列、`each` の反復のどれか。 -/
inductive Judge where
  | node (n : Node)
  | nodes (ns : List Node)
  /-- `each` の反復：反復変数の名前、本体、これから反復する値の列。 -/
  | each (name : String) (body : List Node) (items : List Value)

/-- 項目の列として読める：字句規則（`WFToks`）に合うトークン列に分かれ、trim（`TrimRel`）のあとの項目の列が
文法（`Derives`）に合う。 -/
def Loads (src : String) (nodes : List Node) : Prop :=
  ∃ (toks : List Tok) (items : List Item),
    WFToks toks ∧ unlex toks = src.toList ∧ TrimRel toks items ∧ Derives items nodes

/-- 評価の関係。`P` は方針（§4.7.7）、`stack` は、呼び出し中の `include` の名前（§4.6.3）。`st` は、評価する位置の
出力の文脈（§4.7.1。テンプレートのテキストだけで決まる）。結果は、出力の文字列か、エラー。 -/
inductive Eval (P : Policy) (ps : List (String × String)) :
    List String → Env → Html → Judge → Except Error String → Prop where
  | text {stack : List String} {env : Env} {st : Html} {s : String} :
      Eval P ps stack env st (.node (.text s)) (.ok s)
  | var_unresolved {stack : List String} {env : Env} {st : Html} {p : Path} {m : Modifier} {e : Error} (h : ResolveSpec env p (.error e)) :
      Eval P ps stack env st (.node (.var p m)) (.error e)
  | var_ok {stack : List String} {env : Env} {st : Html} {p : Path} {m : Modifier} {v : Value} {s : String} (h : ResolveSpec env p (.ok v)) (hs : StringifySpec m v (.ok s)) {t : String} (he : EscapeSpec s t) (hp : varAllowed P st = true) (hc : varOk st s = true) :
      Eval P ps stack env st (.node (.var p m)) (.ok t)
  | var_context {stack : List String} {env : Env} {st : Html} {p : Path} {m : Modifier} {v : Value} {s : String} (h : ResolveSpec env p (.ok v)) (hs : StringifySpec m v (.ok s)) (hc : varAllowed P st = false ∨ varOk st s = false) :
      Eval P ps stack env st (.node (.var p m)) (.error .context)
  | var_stringify_error {stack : List String} {env : Env} {st : Html} {p : Path} {m : Modifier} {v : Value} {e : Error} (h : ResolveSpec env p (.ok v)) (hs : StringifySpec m v (.error e)) :
      Eval P ps stack env st (.node (.var p m)) (.error e)
  | unsecure_unresolved {stack : List String} {env : Env} {st : Html} {p : Path} {e : Error} (h : ResolveSpec env p (.error e)) :
      Eval P ps stack env st (.node (.unsecure p)) (.error e)
  | unsecure_ok {stack : List String} {env : Env} {st : Html} {p : Path} {v : Value} {s : String} (h : ResolveSpec env p (.ok v)) (hs : PlainSpec v (.ok s)) :
      Eval P ps stack env st (.node (.unsecure p)) (.ok s)
  | unsecure_stringify_error {stack : List String} {env : Env} {st : Html} {p : Path} {v : Value} {e : Error} (h : ResolveSpec env p (.ok v)) (hs : PlainSpec v (.error e)) :
      Eval P ps stack env st (.node (.unsecure p)) (.error e)
  | if_unresolved {stack : List String} {env : Env} {st : Html} {p : Path} {t : List Node} {b : Option (List Node)} {e : Error} (h : ResolveSpec env p (.error e)) :
      Eval P ps stack env st (.node (.ifN p t b)) (.error e)
  | if_then {stack : List String} {env : Env} {st : Html} {p : Path} {t : List Node} {b : Option (List Node)} {v : Value} {r : Except Error String} (h : ResolveSpec env p (.ok v)) (ht : TruthySpec v true) (hr : Eval P ps stack env st (.nodes t) r) :
      Eval P ps stack env st (.node (.ifN p t b)) r
  | if_else {stack : List String} {env : Env} {st : Html} {p : Path} {t b : List Node} {v : Value} {r : Except Error String} (h : ResolveSpec env p (.ok v)) (ht : TruthySpec v false) (hr : Eval P ps stack env st (.nodes b) r) :
      Eval P ps stack env st (.node (.ifN p t (some b))) r
  | if_empty {stack : List String} {env : Env} {st : Html} {p : Path} {t : List Node} {v : Value} (h : ResolveSpec env p (.ok v)) (ht : TruthySpec v false) :
      Eval P ps stack env st (.node (.ifN p t none)) (.ok "")
  | unless_unresolved {stack : List String} {env : Env} {st : Html} {p : Path} {body : List Node} {e : Error} (h : ResolveSpec env p (.error e)) :
      Eval P ps stack env st (.node (.unlessN p body)) (.error e)
  | unless_skip {stack : List String} {env : Env} {st : Html} {p : Path} {body : List Node} {v : Value} (h : ResolveSpec env p (.ok v)) (ht : TruthySpec v true) :
      Eval P ps stack env st (.node (.unlessN p body)) (.ok "")
  | unless_body {stack : List String} {env : Env} {st : Html} {p : Path} {body : List Node} {v : Value} {r : Except Error String} (h : ResolveSpec env p (.ok v)) (ht : TruthySpec v false) (hr : Eval P ps stack env st (.nodes body) r) :
      Eval P ps stack env st (.node (.unlessN p body)) r
  | each_unresolved {stack : List String} {env : Env} {st : Html} {p : Path} {name : String} {body : List Node} {e : Error} (h : ResolveSpec env p (.error e)) :
      Eval P ps stack env st (.node (.eachN p name body)) (.error e)
  | each_not_array {stack : List String} {env : Env} {st : Html} {p : Path} {name : String} {body : List Node} {v : Value} (h : ResolveSpec env p (.ok v)) (hv : ∀ xs, v ≠ .arr xs) :
      Eval P ps stack env st (.node (.eachN p name body)) (.error .type)
  | each_items {stack : List String} {env : Env} {st : Html} {p : Path} {name : String} {body : List Node} {items : List Value} {r : Except Error String} (h : ResolveSpec env p (.ok (.arr items))) (hr : Eval P ps stack env (eachEntry P st body) (.each name body items) r) :
      Eval P ps stack env st (.node (.eachN p name body)) r
  | include_cycle {stack : List String} {env : Env} {st : Html} {name : String} {args : List (String × Path)} (hc : name ∈ stack) :
      Eval P ps stack env st (.node (.includeN name args)) (.error .include)
  | include_missing {stack : List String} {env : Env} {st : Html} {name : String} {args : List (String × Path)} (hc : name ∉ stack) (hl : Find name ps (none)) :
      Eval P ps stack env st (.node (.includeN name args)) (.error .include)
  | include_syntax {stack : List String} {env : Env} {st : Html} {name : String} {args : List (String × Path)} {src : String} (hc : name ∉ stack) (hl : Find name ps (some src)) (hn : ¬ ∃ body, Loads src body) :
      Eval P ps stack env st (.node (.includeN name args)) (.error .parse)
  | include_context {stack : List String} {env : Env} {st : Html} {name : String} {args : List (String × Path)} {src : String} {body : List Node} (hc : name ∉ stack) (hl : Find name ps (some src)) (hb : Loads src body) (hk : partialOk P body = false) :
      Eval P ps stack env st (.node (.includeN name args)) (.error .context)
  | include_args_error {stack : List String} {env : Env} {st : Html} {name : String} {args : List (String × Path)} {src : String} {body : List Node} {e : Error} (hc : name ∉ stack) (hl : Find name ps (some src)) (hb : Loads src body) (hk : partialOk P body = true) (ha : ArgsSpec env args (.error e)) :
      Eval P ps stack env st (.node (.includeN name args)) (.error e)
  | include_ok {stack : List String} {env : Env} {st : Html} {name : String} {args : List (String × Path)} {src : String} {body : List Node} {bound : List (String × Value)} {r : Except Error String} (hc : name ∉ stack) (hl : Find name ps (some src)) (hb : Loads src body) (hk : partialOk P body = true) (ha : ArgsSpec env args (.ok bound)) (hr : Eval P ps (name :: stack) { env with scopes := bound :: env.scopes } .data (.nodes body) r) :
      Eval P ps stack env st (.node (.includeN name args)) r
  | nodes_nil {stack : List String} {env : Env} {st : Html} :
      Eval P ps stack env st (.nodes []) (.ok "")
  | nodes_cons_ok {stack : List String} {env : Env} {st : Html} {n : Node} {ns : List Node} {a b : String} (h1 : Eval P ps stack env st (.node n) (.ok a)) (h2 : Eval P ps stack env (afterNode P st n) (.nodes ns) (.ok b)) :
      Eval P ps stack env st (.nodes (n :: ns)) (.ok (a ++ b))
  | nodes_cons_head_error {stack : List String} {env : Env} {st : Html} {n : Node} {ns : List Node} {e : Error} (h : Eval P ps stack env st (.node n) (.error e)) :
      Eval P ps stack env st (.nodes (n :: ns)) (.error e)
  | nodes_cons_tail_error {stack : List String} {env : Env} {st : Html} {n : Node} {ns : List Node} {a : String} {e : Error} (h1 : Eval P ps stack env st (.node n) (.ok a)) (h2 : Eval P ps stack env (afterNode P st n) (.nodes ns) (.error e)) :
      Eval P ps stack env st (.nodes (n :: ns)) (.error e)
  | each_nil {stack : List String} {env : Env} {st : Html} {name : String} {body : List Node} :
      Eval P ps stack env st (.each name body []) (.ok "")
  | each_shadow {stack : List String} {env : Env} {st : Html} {name : String} {body : List Node} {it : Value} {its : List Value} (hb : BindsSpec env name) :
      Eval P ps stack env st (.each name body (it :: its)) (.error .shadowing)
  | each_cons_ok {stack : List String} {env : Env} {st : Html} {name : String} {body : List Node} {it : Value} {its : List Value} {a b : String} (hb : ¬ BindsSpec env name) (h1 : Eval P ps stack { env with scopes := [(name, it)] :: env.scopes } st (.nodes body) (.ok a)) (h2 : Eval P ps stack env st (.each name body its) (.ok b)) :
      Eval P ps stack env st (.each name body (it :: its)) (.ok (a ++ b))
  | each_cons_head_error {stack : List String} {env : Env} {st : Html} {name : String} {body : List Node} {it : Value} {its : List Value} {e : Error} (hb : ¬ BindsSpec env name) (h1 : Eval P ps stack { env with scopes := [(name, it)] :: env.scopes } st (.nodes body) (.error e)) :
      Eval P ps stack env st (.each name body (it :: its)) (.error e)
  | each_cons_tail_error {stack : List String} {env : Env} {st : Html} {name : String} {body : List Node} {it : Value} {its : List Value} {a : String} {e : Error} (hb : ¬ BindsSpec env name) (h1 : Eval P ps stack { env with scopes := [(name, it)] :: env.scopes } st (.nodes body) (.ok a)) (h2 : Eval P ps stack env st (.each name body its) (.error e)) :
      Eval P ps stack env st (.each name body (it :: its)) (.error e)

end Natsuzora
