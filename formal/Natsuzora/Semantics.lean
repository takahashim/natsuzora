import Natsuzora.EndToEnd

/-! 評価の参照仕様（`spec/spec.md` §3〜§6）。

`Eval.lean` の `renderLevel` は、評価を行う関数（実装）である。この参照仕様は、同じ評価を、
大域的な関係として、実装とは別に書いたもので、`Semantics` の関係が成り立つことが、
`spec.md` の規則に従って評価できることの意味になる。`renderLevel` との一致は `SemanticsProofs.lean`
で示す。`Grammar.lean`、`LexGrammar.lean` と同じく、`spec.md` と見比べて読む人が、意味を保証する。

結果は `Except Error String`（出力の文字列か、エラー）で、関係は、結果が一意に決まる（決定的である）
ことを、`SemanticsProofs.lean` で示す。

名前解決（`Env.resolve`、§5.1）、反復変数の重なりの検査（`Env.binds`、§5.2）、文字列化
（`stringifyWith`、§3.4、§4.4）、エスケープ（`escape`、§4.4）、真偽判定（`Value.truthy`、§3.3）は、
単純な関数なので、ここではそのまま使う。実装の関数を使わない形は `Independent.lean`（`EvalI`）にあり、`eval_iff` で同値である。

| `spec.md` | この関係の規則 |
|-----------|----------------|
| §4.4 変数展開 | `Eval.var_*` |
| §4.5.3 unsecure | `Eval.unsecure_*` |
| §4.5.1 if、unless | `Eval.if_*`、`Eval.unless_*` |
| §4.5.2 each、§5.2 シャドーイング | `Eval.each_*` |
| §4.6 include、§4.6.2.1 評価の順序、§4.6.3 循環 | `Eval.include_*` |
| §6 エラーの順序 | `Eval.nodes_cons_*`、`RenderSpec` |
-/

namespace Natsuzora

/-- 項目の列として読める：字句規則と文法に合う（`Accepts` の、節点の列つき）。 -/
def Loads (src : String) (nodes : List Node) : Prop :=
  ∃ toks : List Tok, WFToks toks ∧ unlex toks = src.toList ∧ Derives (applyTrim toks) nodes

/-- `Except` の結果を、`render` の結果に直す。 -/
def toOutcome : Except Error String → Outcome
  | .ok out => .ok out
  | .error e => .error e

/-- 評価の対象：節点 1 つ、節点の列、`each` の反復のどれか。 -/
inductive Judge where
  | node (n : Node)
  | nodes (ns : List Node)
  /-- `each` の反復：反復変数の名前、本体、これから反復する値の列。 -/
  | each (name : String) (body : List Node) (items : List Value)

/-- 評価の関係。`stack` は、呼び出し中の `include` の名前（§4.6.3）。
結果は、出力の文字列か、エラー。 -/
inductive Eval (ps : List (String × String)) :
    List String → Env → Judge → Except Error String → Prop where
  -- 節点 1 つ
  /-- テキストは、そのまま出力する。 -/
  | text (stack : List String) (env : Env) (s : String) :
      Eval ps stack env (.node (.text s)) (.ok s)
  /-- §4.4：名前解決に失敗すれば、修飾子によらず、そのエラー。 -/
  | var_unresolved (stack : List String) (env : Env) (p : Path) (m : Modifier) (e : Error)
      (h : env.resolve p = .error e) : Eval ps stack env (.node (.var p m)) (.error e)
  /-- §4.4：文字列化に成功すれば、HTML エスケープして出力する。 -/
  | var_ok (stack : List String) (env : Env) (p : Path) (m : Modifier) (v : Value) (s : String)
      (h : env.resolve p = .ok v) (hs : stringifyWith m v = .ok s) :
      Eval ps stack env (.node (.var p m)) (.ok (escape s))
  /-- §4.4：文字列化に失敗すれば、そのエラー（修飾子の表）。 -/
  | var_stringify_error (stack : List String) (env : Env) (p : Path) (m : Modifier) (v : Value)
      (e : Error) (h : env.resolve p = .ok v) (hs : stringifyWith m v = .error e) :
      Eval ps stack env (.node (.var p m)) (.error e)
  /-- §4.5.3：`unsecure` は、エスケープしない。 -/
  | unsecure_unresolved (stack : List String) (env : Env) (p : Path) (e : Error)
      (h : env.resolve p = .error e) : Eval ps stack env (.node (.unsecure p)) (.error e)
  | unsecure_ok (stack : List String) (env : Env) (p : Path) (v : Value) (s : String)
      (h : env.resolve p = .ok v) (hs : v.stringify = .ok s) :
      Eval ps stack env (.node (.unsecure p)) (.ok s)
  | unsecure_stringify_error (stack : List String) (env : Env) (p : Path) (v : Value) (e : Error)
      (h : env.resolve p = .ok v) (hs : v.stringify = .error e) :
      Eval ps stack env (.node (.unsecure p)) (.error e)
  /-- §4.5.1：`if`。条件の名前解決に失敗すれば、そのエラー。 -/
  | if_unresolved (stack : List String) (env : Env) (p : Path) (t : List Node)
      (b : Option (List Node)) (e : Error) (h : env.resolve p = .error e) :
      Eval ps stack env (.node (.ifN p t b)) (.error e)
  | if_then (stack : List String) (env : Env) (p : Path) (t : List Node) (b : Option (List Node))
      (v : Value) (r : Except Error String) (h : env.resolve p = .ok v) (ht : v.truthy = true)
      (hr : Eval ps stack env (.nodes t) r) : Eval ps stack env (.node (.ifN p t b)) r
  | if_else (stack : List String) (env : Env) (p : Path) (t b : List Node) (v : Value)
      (r : Except Error String) (h : env.resolve p = .ok v) (ht : v.truthy = false)
      (hr : Eval ps stack env (.nodes b) r) : Eval ps stack env (.node (.ifN p t (some b))) r
  | if_empty (stack : List String) (env : Env) (p : Path) (t : List Node) (v : Value)
      (h : env.resolve p = .ok v) (ht : v.truthy = false) :
      Eval ps stack env (.node (.ifN p t none)) (.ok "")
  /-- §4.5.1：`unless`。 -/
  | unless_unresolved (stack : List String) (env : Env) (p : Path) (body : List Node) (e : Error)
      (h : env.resolve p = .error e) : Eval ps stack env (.node (.unlessN p body)) (.error e)
  | unless_skip (stack : List String) (env : Env) (p : Path) (body : List Node) (v : Value)
      (h : env.resolve p = .ok v) (ht : v.truthy = true) :
      Eval ps stack env (.node (.unlessN p body)) (.ok "")
  | unless_body (stack : List String) (env : Env) (p : Path) (body : List Node) (v : Value)
      (r : Except Error String) (h : env.resolve p = .ok v) (ht : v.truthy = false)
      (hr : Eval ps stack env (.nodes body) r) : Eval ps stack env (.node (.unlessN p body)) r
  /-- §4.5.2：`each`。対象の名前解決に失敗すれば、そのエラー。配列でなければ、型エラー。 -/
  | each_unresolved (stack : List String) (env : Env) (p : Path) (name : String)
      (body : List Node) (e : Error) (h : env.resolve p = .error e) :
      Eval ps stack env (.node (.eachN p name body)) (.error e)
  | each_not_array (stack : List String) (env : Env) (p : Path) (name : String)
      (body : List Node) (v : Value) (h : env.resolve p = .ok v) (hv : ∀ xs, v ≠ .arr xs) :
      Eval ps stack env (.node (.eachN p name body)) (.error .type)
  | each_items (stack : List String) (env : Env) (p : Path) (name : String) (body : List Node)
      (items : List Value) (r : Except Error String) (h : env.resolve p = .ok (.arr items))
      (hr : Eval ps stack env (.each name body items) r) :
      Eval ps stack env (.node (.eachN p name body)) r
  /-- §4.6.3：呼び出し中の名前の `include` は、循環参照。 -/
  | include_cycle (stack : List String) (env : Env) (name : String) (args : List (String × Path))
      (hc : name ∈ stack) : Eval ps stack env (.node (.includeN name args)) (.error .include)
  /-- §4.6.1：パーシャルが見つからなければ、Include エラー。 -/
  | include_missing (stack : List String) (env : Env) (name : String) (args : List (String × Path))
      (hc : name ∉ stack) (hl : ps.lookup name = none) :
      Eval ps stack env (.node (.includeN name args)) (.error .include)
  /-- §6：パーシャルの構文が正しくなければ、構文エラー（`include` を評価する時点で）。 -/
  | include_syntax (stack : List String) (env : Env) (name : String) (args : List (String × Path))
      (src : String) (hc : name ∉ stack) (hl : ps.lookup name = some src)
      (hn : ¬ ∃ body, Loads src body) :
      Eval ps stack env (.node (.includeN name args)) (.error .parse)
  /-- §4.6.2.1：引数の評価（左から順）に失敗すれば、そのエラー。 -/
  | include_args_error (stack : List String) (env : Env) (name : String)
      (args : List (String × Path)) (src : String) (body : List Node) (e : Error)
      (hc : name ∉ stack) (hl : ps.lookup name = some src) (hb : Loads src body)
      (ha : (args.mapM fun (k, p) => do pure (k, ← env.resolve p)) = .error e) :
      Eval ps stack env (.node (.includeN name args)) (.error e)
  /-- §4.6.2：引数だけを束縛した新しいスコープで、パーシャルの本体を評価する。 -/
  | include_ok (stack : List String) (env : Env) (name : String) (args : List (String × Path))
      (src : String) (body : List Node) (bound : List (String × Value))
      (r : Except Error String) (hc : name ∉ stack) (hl : ps.lookup name = some src)
      (hb : Loads src body)
      (ha : (args.mapM fun (k, p) => do pure (k, ← env.resolve p)) = .ok bound)
      (hr : Eval ps (name :: stack) { env with scopes := bound :: env.scopes } (.nodes body) r) :
      Eval ps stack env (.node (.includeN name args)) r
  -- 節点の列：最初に起きたエラーだけが、結果になる（§6）
  | nodes_nil (stack : List String) (env : Env) : Eval ps stack env (.nodes []) (.ok "")
  | nodes_cons_ok (stack : List String) (env : Env) (n : Node) (ns : List Node) (a b : String)
      (h1 : Eval ps stack env (.node n) (.ok a)) (h2 : Eval ps stack env (.nodes ns) (.ok b)) :
      Eval ps stack env (.nodes (n :: ns)) (.ok (a ++ b))
  /-- 先頭の節点がエラーなら、残りは評価されない。 -/
  | nodes_cons_head_error (stack : List String) (env : Env) (n : Node) (ns : List Node)
      (e : Error) (h : Eval ps stack env (.node n) (.error e)) :
      Eval ps stack env (.nodes (n :: ns)) (.error e)
  | nodes_cons_tail_error (stack : List String) (env : Env) (n : Node) (ns : List Node) (a : String)
      (e : Error) (h1 : Eval ps stack env (.node n) (.ok a))
      (h2 : Eval ps stack env (.nodes ns) (.error e)) :
      Eval ps stack env (.nodes (n :: ns)) (.error e)
  -- `each` の反復：反復ごとに、反復変数が見えている名前と重ならないかを検査する（§5.2）
  | each_nil (stack : List String) (env : Env) (name : String) (body : List Node) :
      Eval ps stack env (.each name body []) (.ok "")
  | each_shadow (stack : List String) (env : Env) (name : String) (body : List Node) (it : Value)
      (its : List Value) (hb : env.binds name = true) :
      Eval ps stack env (.each name body (it :: its)) (.error .shadowing)
  | each_cons_ok (stack : List String) (env : Env) (name : String) (body : List Node) (it : Value)
      (its : List Value) (a b : String) (hb : env.binds name = false)
      (h1 : Eval ps stack { env with scopes := [(name, it)] :: env.scopes } (.nodes body) (.ok a))
      (h2 : Eval ps stack env (.each name body its) (.ok b)) :
      Eval ps stack env (.each name body (it :: its)) (.ok (a ++ b))
  | each_cons_head_error (stack : List String) (env : Env) (name : String) (body : List Node)
      (it : Value) (its : List Value) (e : Error) (hb : env.binds name = false)
      (h1 : Eval ps stack { env with scopes := [(name, it)] :: env.scopes } (.nodes body)
        (.error e)) :
      Eval ps stack env (.each name body (it :: its)) (.error e)
  | each_cons_tail_error (stack : List String) (env : Env) (name : String) (body : List Node)
      (it : Value) (its : List Value) (a : String) (e : Error) (hb : env.binds name = false)
      (h1 : Eval ps stack { env with scopes := [(name, it)] :: env.scopes } (.nodes body) (.ok a))
      (h2 : Eval ps stack env (.each name body its) (.error e)) :
      Eval ps stack env (.each name body (it :: its)) (.error e)

/-- 節点 1 つの評価。 -/
abbrev EvalNode (ps : List (String × String)) (stack : List String) (env : Env) (n : Node)
    (r : Except Error String) : Prop := Eval ps stack env (.node n) r

/-- 節点の列の評価。 -/
abbrev EvalNodes (ps : List (String × String)) (stack : List String) (env : Env)
    (ns : List Node) (r : Except Error String) : Prop := Eval ps stack env (.nodes ns) r

/-- `render` の参照仕様（§6）：構文、入力データの検査、評価の順。 -/
inductive RenderSpec (src : String) (data : Value) (ps : List (String × String)) :
    Outcome → Prop where
  /-- 字句規則か文法に合わなければ、データの検査より先に、構文エラー。 -/
  | reject (h : ¬ ∃ nodes, Loads src nodes) : RenderSpec src data ps (.error .parse)
  /-- 入力データが、連想配列でないか、禁じられた値を含めば、型エラー（§3.2）。 -/
  | bad_data (nodes : List Node) (hl : Loads src nodes) (hd : data.validRoot = false) :
      RenderSpec src data ps (.error .type)
  /-- ルートの連想配列の下で、節点の列を評価する。呼び出し中の `include` は空から始まる。 -/
  | run (nodes : List Node) (kvs : List (String × Value)) (r : Except Error String)
      (hl : Loads src nodes) (hd : data = .obj kvs) (hv : data.validRoot = true)
      (he : EvalNodes ps [] { root := kvs } nodes r) :
      RenderSpec src data ps (toOutcome r)

end Natsuzora
