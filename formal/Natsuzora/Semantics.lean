import Natsuzora.Spec.Render
import Natsuzora.Spec.Eval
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
単純な関数なので、ここではそのまま使う。実装の関数を使わない形は `Independent.lean`（`Eval`）にあり、`eval_iff` で同値である。

| `spec.md` | この関係の規則 |
|-----------|----------------|
| §4.4 変数展開、§4.7 出力の文脈 | `EvalF.var_*` |
| §4.5.3 unsecure | `EvalF.unsecure_*` |
| §4.5.1 if、unless | `EvalF.if_*`、`EvalF.unless_*` |
| §4.5.2 each、§5.2 シャドーイング | `EvalF.each_*` |
| §4.6 include、§4.6.2.1 評価の順序、§4.6.3 循環、§4.7.6 パーシャルの文脈 | `EvalF.include_*` |
| §6 エラーの順序 | `EvalF.nodes_cons_*`、`RenderSpecF` |
-/

namespace Natsuzora

/-- 項目の列として読める：字句規則と文法に合う（`Accepts` の、節点の列つき）。 -/
def LoadsF (src : String) (nodes : List Node) : Prop :=
  ∃ toks : List Tok, WFToksF toks ∧ unlex toks = src.toList ∧ Derives (applyTrim toks) nodes

/-- 評価の関係。`P` は方針（§4.7.7）、`stack` は、呼び出し中の `include` の名前（§4.6.3）。`st` は、評価する位置の
出力の文脈（§4.7.1。テンプレートのテキストだけで決まる）。結果は、出力の文字列か、エラー。 -/
inductive EvalF (P : Policy) (ps : List (String × String)) :
    List String → Env → Html → Judge → Except Error String → Prop where
  -- 節点 1 つ
  /-- テキストは、そのまま出力する。 -/
  | text {stack : List String} {env : Env} {st : Html} {s : String} :
      EvalF P ps stack env st (.node (.text s)) (.ok s)
  /-- §4.4：名前解決に失敗すれば、修飾子によらず、そのエラー。 -/
  | var_unresolved {stack : List String} {env : Env} {st : Html} {p : Path} {m : Modifier} {e : Error}
      (h : env.resolve p = .error e) : EvalF P ps stack env st (.node (.var p m)) (.error e)
  /-- §4.4：文字列化に成功すれば、HTML エスケープして出力する。 -/
  | var_ok {stack : List String} {env : Env} {st : Html} {p : Path} {m : Modifier} {v : Value} {s : String}
      (h : env.resolve p = .ok v) (hs : stringifyWith m v = .ok s) (hp : varAllowed P st = true)
      (hc : varOk st s = true) :
      EvalF P ps stack env st (.node (.var p m)) (.ok (escape s))
  /-- §4.7.4、§4.7.5：出力の文脈が、変数展開を許さないか、値が検査に通らなければ、文脈エラー。 -/
  | var_context {stack : List String} {env : Env} {st : Html} {p : Path} {m : Modifier} {v : Value}
      {s : String} (h : env.resolve p = .ok v) (hs : stringifyWith m v = .ok s)
      (hc : varAllowed P st = false ∨ varOk st s = false) :
      EvalF P ps stack env st (.node (.var p m)) (.error .context)
  /-- §4.4：文字列化に失敗すれば、そのエラー（修飾子の表）。 -/
  | var_stringify_error {stack : List String} {env : Env} {st : Html} {p : Path} {m : Modifier} {v : Value}
      {e : Error} (h : env.resolve p = .ok v) (hs : stringifyWith m v = .error e) :
      EvalF P ps stack env st (.node (.var p m)) (.error e)
  /-- §4.5.3：`unsecure` は、エスケープしない。 -/
  | unsecure_unresolved {stack : List String} {env : Env} {st : Html} {p : Path} {e : Error}
      (h : env.resolve p = .error e) : EvalF P ps stack env st (.node (.unsecure p)) (.error e)
  | unsecure_ok {stack : List String} {env : Env} {st : Html} {p : Path} {v : Value} {s : String}
      (h : env.resolve p = .ok v) (hs : v.stringify = .ok s) :
      EvalF P ps stack env st (.node (.unsecure p)) (.ok s)
  | unsecure_stringify_error {stack : List String} {env : Env} {st : Html} {p : Path} {v : Value} {e : Error}
      (h : env.resolve p = .ok v) (hs : v.stringify = .error e) :
      EvalF P ps stack env st (.node (.unsecure p)) (.error e)
  /-- §4.5.1：`if`。条件の名前解決に失敗すれば、そのエラー。 -/
  | if_unresolved {stack : List String} {env : Env} {st : Html} {p : Path} {t : List Node}
      {b : Option (List Node)} {e : Error} (h : env.resolve p = .error e) :
      EvalF P ps stack env st (.node (.ifN p t b)) (.error e)
  | if_then {stack : List String} {env : Env} {st : Html} {p : Path} {t : List Node} {b : Option (List Node)}
      {v : Value} {r : Except Error String} (h : env.resolve p = .ok v) (ht : v.truthy = true)
      (hr : EvalF P ps stack env st (.nodes t) r) : EvalF P ps stack env st (.node (.ifN p t b)) r
  | if_else {stack : List String} {env : Env} {st : Html} {p : Path} {t b : List Node} {v : Value}
      {r : Except Error String} (h : env.resolve p = .ok v) (ht : v.truthy = false)
      (hr : EvalF P ps stack env st (.nodes b) r) : EvalF P ps stack env st (.node (.ifN p t (some b))) r
  | if_empty {stack : List String} {env : Env} {st : Html} {p : Path} {t : List Node} {v : Value}
      (h : env.resolve p = .ok v) (ht : v.truthy = false) :
      EvalF P ps stack env st (.node (.ifN p t none)) (.ok "")
  /-- §4.5.1：`unless`。 -/
  | unless_unresolved {stack : List String} {env : Env} {st : Html} {p : Path} {body : List Node} {e : Error}
      (h : env.resolve p = .error e) : EvalF P ps stack env st (.node (.unlessN p body)) (.error e)
  | unless_skip {stack : List String} {env : Env} {st : Html} {p : Path} {body : List Node} {v : Value}
      (h : env.resolve p = .ok v) (ht : v.truthy = true) :
      EvalF P ps stack env st (.node (.unlessN p body)) (.ok "")
  | unless_body {stack : List String} {env : Env} {st : Html} {p : Path} {body : List Node} {v : Value}
      {r : Except Error String} (h : env.resolve p = .ok v) (ht : v.truthy = false)
      (hr : EvalF P ps stack env st (.nodes body) r) : EvalF P ps stack env st (.node (.unlessN p body)) r
  /-- §4.5.2：`each`。対象の名前解決に失敗すれば、そのエラー。配列でなければ、型エラー。 -/
  | each_unresolved {stack : List String} {env : Env} {st : Html} {p : Path} {name : String}
      {body : List Node} {e : Error} (h : env.resolve p = .error e) :
      EvalF P ps stack env st (.node (.eachN p name body)) (.error e)
  | each_not_array {stack : List String} {env : Env} {st : Html} {p : Path} {name : String}
      {body : List Node} {v : Value} (h : env.resolve p = .ok v) (hv : ∀ xs, v ≠ .arr xs) :
      EvalF P ps stack env st (.node (.eachN p name body)) (.error .type)
  | each_items {stack : List String} {env : Env} {st : Html} {p : Path} {name : String} {body : List Node}
      {items : List Value} {r : Except Error String} (h : env.resolve p = .ok (.arr items))
      (hr : EvalF P ps stack env (eachEntry P st body) (.each name body items) r) :
      EvalF P ps stack env st (.node (.eachN p name body)) r
  /-- §4.6.3：呼び出し中の名前の `include` は、循環参照。 -/
  | include_cycle {stack : List String} {env : Env} {st : Html} {name : String} {args : List (String × Path)}
      (hc : name ∈ stack) : EvalF P ps stack env st (.node (.includeN name args)) (.error .include)
  /-- §4.6.1：パーシャルが見つからなければ、Include エラー。 -/
  | include_missing {stack : List String} {env : Env} {st : Html} {name : String} {args : List (String × Path)}
      (hc : name ∉ stack) (hl : ps.lookup name = none) :
      EvalF P ps stack env st (.node (.includeN name args)) (.error .include)
  /-- §6：パーシャルの構文が正しくなければ、構文エラー（`include` を評価する時点で）。 -/
  | include_syntax {stack : List String} {env : Env} {st : Html} {name : String} {args : List (String × Path)}
      {src : String} (hc : name ∉ stack) (hl : ps.lookup name = some src)
      (hn : ¬ ∃ body, LoadsF src body) :
      EvalF P ps stack env st (.node (.includeN name args)) (.error .parse)
  /-- §4.7.6：パーシャルが、テキストの状態で始まりテキストの状態で終わらなければ、文脈エラー。 -/
  | include_context {stack : List String} {env : Env} {st : Html} {name : String}
      {args : List (String × Path)} {src : String} {body : List Node}
      (hc : name ∉ stack) (hl : ps.lookup name = some src) (hb : LoadsF src body)
      (hk : partialOk P body = false) :
      EvalF P ps stack env st (.node (.includeN name args)) (.error .context)
  /-- §4.6.2.1：引数の評価（左から順）に失敗すれば、そのエラー。 -/
  | include_args_error {stack : List String} {env : Env} {st : Html} {name : String}
      {args : List (String × Path)} {src : String} {body : List Node} {e : Error}
      (hc : name ∉ stack) (hl : ps.lookup name = some src) (hb : LoadsF src body)
      (hk : partialOk P body = true)
      (ha : (args.mapM fun (k, p) => do pure (k, ← env.resolve p)) = .error e) :
      EvalF P ps stack env st (.node (.includeN name args)) (.error e)
  /-- §4.6.2：引数だけを束縛した新しいスコープで、パーシャルの本体を評価する。 -/
  | include_ok {stack : List String} {env : Env} {st : Html} {name : String} {args : List (String × Path)}
      {src : String} {body : List Node} {bound : List (String × Value)}
      {r : Except Error String} (hc : name ∉ stack) (hl : ps.lookup name = some src)
      (hb : LoadsF src body) (hk : partialOk P body = true)
      (ha : (args.mapM fun (k, p) => do pure (k, ← env.resolve p)) = .ok bound)
      (hr : EvalF P ps (name :: stack) { env with scopes := bound :: env.scopes } .data (.nodes body) r) :
      EvalF P ps stack env st (.node (.includeN name args)) r
  -- 節点の列：最初に起きたエラーだけが、結果になる（§6）
  | nodes_nil {stack : List String} {env : Env} {st : Html} : EvalF P ps stack env st (.nodes []) (.ok "")
  | nodes_cons_ok {stack : List String} {env : Env} {st : Html} {n : Node} {ns : List Node} {a b : String}
      (h1 : EvalF P ps stack env st (.node n) (.ok a)) (h2 : EvalF P ps stack env (afterNode P st n) (.nodes ns) (.ok b)) :
      EvalF P ps stack env st (.nodes (n :: ns)) (.ok (a ++ b))
  /-- 先頭の節点がエラーなら、残りは評価されない。 -/
  | nodes_cons_head_error {stack : List String} {env : Env} {st : Html} {n : Node} {ns : List Node}
      {e : Error} (h : EvalF P ps stack env st (.node n) (.error e)) :
      EvalF P ps stack env st (.nodes (n :: ns)) (.error e)
  | nodes_cons_tail_error {stack : List String} {env : Env} {st : Html} {n : Node} {ns : List Node} {a : String}
      {e : Error} (h1 : EvalF P ps stack env st (.node n) (.ok a))
      (h2 : EvalF P ps stack env (afterNode P st n) (.nodes ns) (.error e)) :
      EvalF P ps stack env st (.nodes (n :: ns)) (.error e)
  -- `each` の反復：反復ごとに、反復変数が見えている名前と重ならないかを検査する（§5.2）
  | each_nil {stack : List String} {env : Env} {st : Html} {name : String} {body : List Node} :
      EvalF P ps stack env st (.each name body []) (.ok "")
  | each_shadow {stack : List String} {env : Env} {st : Html} {name : String} {body : List Node} {it : Value}
      {its : List Value} (hb : env.binds name = true) :
      EvalF P ps stack env st (.each name body (it :: its)) (.error .shadowing)
  | each_cons_ok {stack : List String} {env : Env} {st : Html} {name : String} {body : List Node} {it : Value}
      {its : List Value} {a b : String} (hb : env.binds name = false)
      (h1 : EvalF P ps stack { env with scopes := [(name, it)] :: env.scopes } st (.nodes body) (.ok a))
      (h2 : EvalF P ps stack env st (.each name body its) (.ok b)) :
      EvalF P ps stack env st (.each name body (it :: its)) (.ok (a ++ b))
  | each_cons_head_error {stack : List String} {env : Env} {st : Html} {name : String} {body : List Node}
      {it : Value} {its : List Value} {e : Error} (hb : env.binds name = false)
      (h1 : EvalF P ps stack { env with scopes := [(name, it)] :: env.scopes } st (.nodes body)
        (.error e)) :
      EvalF P ps stack env st (.each name body (it :: its)) (.error e)
  | each_cons_tail_error {stack : List String} {env : Env} {st : Html} {name : String} {body : List Node}
      {it : Value} {its : List Value} {a : String} {e : Error} (hb : env.binds name = false)
      (h1 : EvalF P ps stack { env with scopes := [(name, it)] :: env.scopes } st (.nodes body) (.ok a))
      (h2 : EvalF P ps stack env st (.each name body its) (.error e)) :
      EvalF P ps stack env st (.each name body (it :: its)) (.error e)

/-- 節点 1 つの評価。 -/
abbrev EvalNodeF (P : Policy) (ps : List (String × String)) (stack : List String) (env : Env) (st : Html) (n : Node)
    (r : Except Error String) : Prop := EvalF P ps stack env st (.node n) r

/-- 節点の列の評価。 -/
abbrev EvalNodesF (P : Policy) (ps : List (String × String)) (stack : List String) (env : Env) (st : Html)
    (ns : List Node) (r : Except Error String) : Prop := EvalF P ps stack env st (.nodes ns) r

/-- `render` の参照仕様（§6）：構文、出力の文脈の解析、入力データの検査、評価の順。 -/
inductive RenderSpecF (P : Policy) (src : String) (data : Value) (ps : List (String × String)) :
    Outcome → Prop where
  /-- 字句規則か文法に合わなければ、データの検査より先に、構文エラー。 -/
  | reject (h : ¬ ∃ nodes, LoadsF src nodes) : RenderSpecF P src data ps (.error .parse)
  /-- 出力の文脈の解析に失敗すれば、データの検査より先に、文脈エラー（§4.7.1）。 -/
  | context (nodes : List Node) (hl : LoadsF src nodes) (hk : analyzeNodes P .data nodes = none) :
      RenderSpecF P src data ps (.error .context)
  /-- 入力データが、連想配列でないか、禁じられた値を含めば、型エラー（§3.2）。 -/
  | bad_data (nodes : List Node) (hl : LoadsF src nodes) (hk : (analyzeNodes P .data nodes).isSome)
      (hd : data.validRoot = false) :
      RenderSpecF P src data ps (.error .type)
  /-- ルートの連想配列の下で、節点の列を評価する。呼び出し中の `include` は空から始まる。 -/
  | run (nodes : List Node) (kvs : List (String × Value)) (r : Except Error String)
      (hl : LoadsF src nodes) (hk : (analyzeNodes P .data nodes).isSome) (hd : data = .obj kvs)
      (hv : data.validRoot = true) (he : EvalNodesF P ps [] { root := kvs } .data nodes r) :
      RenderSpecF P src data ps (toOutcome r)

end Natsuzora
