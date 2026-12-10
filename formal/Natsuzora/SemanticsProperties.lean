import Natsuzora.SemanticsProofs

/-! 参照仕様から導く、すべての入力についての性質（`spec/formal.md` の E4）。

`Semantics.lean` の関係と、`SemanticsProofs.lean` の一致（`render_iff`、`renderLevel_iff_eval`）から導く。 -/

namespace Natsuzora

/-! ### 決定性と全域性 -/

/-- `render` の参照仕様は決定的である：同じ入力に、結果は 1 つ。 -/
theorem renderSpec_deterministic {src : String} {data : Value} {ps : List (String × String)}
    {o1 o2 : Outcome} (h1 : RenderSpec src data ps o1) (h2 : RenderSpec src data ps o2) :
    o1 = o2 := by
  rw [← (render_iff src data ps o1).mpr h1, ← (render_iff src data ps o2).mpr h2]

/-- 全域である：どの入力にも、結果がある。 -/
theorem renderSpec_total (src : String) (data : Value) (ps : List (String × String)) :
    ∃ o, RenderSpec src data ps o :=
  ⟨render src data ps, (render_iff src data ps _).mp rfl⟩

/-- 節点の列の評価は、決定的である（燃料が足りる範囲で、実装の関数と一致するため）。 -/
theorem evalNodes_deterministic {ps : List (String × String)} {stack : List String} {env : Env}
    {nodes : List Node} {r1 r2 : Except Error String} (h1 : EvalNodes ps stack env nodes r1)
    (h2 : EvalNodes ps stack env nodes r2) : r1 = r2 := by
  have hf : remaining ps stack < remaining ps stack + 1 := Nat.lt_succ_self _
  rw [← (renderLevel_iff_eval ps _ stack env nodes r1 hf).mpr h1,
    ← (renderLevel_iff_eval ps _ stack env nodes r2 hf).mpr h2]

/-! ### 評価の順序（§6） -/

/-- 先頭の節点がエラーになれば、残りの節点が何であっても、そのエラーが結果になる。 -/
theorem eval_first_error {ps : List (String × String)} {stack : List String} {env : Env}
    {n : Node} {ns : List Node} {e : Error} {r : Except Error String}
    (h : EvalNode ps stack env n (.error e)) (hr : EvalNodes ps stack env (n :: ns) r) :
    r = .error e :=
  evalNodes_deterministic hr (Eval.nodes_cons_head_error _ _ _ _ _ h)

/-! ### エスケープの安全性（XSS 対策）

`unsecure` を使わないテンプレートでは、データの値は、HTML エスケープを通ってしか出力に入らない。
エスケープの出力には、`<`、`>`、`"`、`'` が現れない（`escape_no_special`）ので、出力に現れるこれらの文字は、
必ず、テンプレート（またはパーシャル）のテキストに書かれたものである。 -/

/-- HTML で特別な意味を持つ 4 文字。 -/
def isSpecial (c : Char) : Bool := c == '<' || c == '>' || c == '"' || c == '\''

mutual
  /-- `unsecure` を含まない。 -/
  def NoUnsecureNode : Node → Prop
    | .text _ => True
    | .var _ _ => True
    | .unsecure _ => False
    | .ifN _ t e => NoUnsecureNodes t ∧ NoUnsecureOpt e
    | .unlessN _ body => NoUnsecureNodes body
    | .eachN _ _ body => NoUnsecureNodes body
    | .includeN _ _ => True

  def NoUnsecureNodes : List Node → Prop
    | [] => True
    | n :: ns => NoUnsecureNode n ∧ NoUnsecureNodes ns

  def NoUnsecureOpt : Option (List Node) → Prop
    | none => True
    | some b => NoUnsecureNodes b
end

mutual
  /-- テンプレートに書かれたテキストの文字（`include` の先のパーシャルは含まない）。 -/
  def textCharsNode : Node → List Char
    | .text s => s.toList
    | .var _ _ => []
    | .unsecure _ => []
    | .ifN _ t e => textCharsNodes t ++ textCharsOpt e
    | .unlessN _ body => textCharsNodes body
    | .eachN _ _ body => textCharsNodes body
    | .includeN _ _ => []

  def textCharsNodes : List Node → List Char
    | [] => []
    | n :: ns => textCharsNode n ++ textCharsNodes ns

  def textCharsOpt : Option (List Node) → List Char
    | none => []
    | some b => textCharsNodes b
end

def JSafe : Judge → Prop
  | .node n => NoUnsecureNode n
  | .nodes ns => NoUnsecureNodes ns
  | .each _ body _ => NoUnsecureNodes body

def JChars : Judge → List Char
  | .node n => textCharsNode n
  | .nodes ns => textCharsNodes ns
  | .each _ body _ => textCharsNodes body

/-- パーシャルに書かれたテキストの文字：読み込めるパーシャルの本体のテキストの文字。 -/
def PartialChars (ps : List (String × String)) (c : Char) : Prop :=
  ∃ k src body, (k, src) ∈ ps ∧ Loads src body ∧ c ∈ textCharsNodes body

/-- どのパーシャルも、`unsecure` を含まない。 -/
def PartialsSafe (ps : List (String × String)) : Prop :=
  ∀ k src body, (k, src) ∈ ps → Loads src body → NoUnsecureNodes body

theorem lookup_mem_pair (ps : List (String × String)) (k v : String) (h : ps.lookup k = some v) :
    (k, v) ∈ ps := by
  induction ps with
  | nil => simp [List.lookup] at h
  | cons kv t ih =>
    obtain ⟨a, b⟩ := kv
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      subst h
      have : k = a := by simpa using hk
      subst this
      simp
    · exact List.mem_cons_of_mem _ (ih h)

/-- エスケープの安全性：`unsecure` を使わなければ、出力に現れる `<`、`>`、`"`、`'` は、
テンプレートかパーシャルのテキストに書かれたものである。データの値からは、入らない。 -/
theorem xss_safe (ps : List (String × String)) (hps : PartialsSafe ps)
    {stack : List String} {env : Env} {j : Judge} {r : Except Error String}
    (h : Eval ps stack env j r) :
    JSafe j → ∀ out, r = .ok out → ∀ c ∈ out.toList, isSpecial c = true →
      c ∈ JChars j ∨ PartialChars ps c := by
  induction h with
  | text _ _ s =>
    intro _ out hr c hc _
    cases hr
    exact Or.inl (by simpa [JChars, textCharsNode] using hc)
  | var_unresolved => intro _ out hr; cases hr
  | var_ok _ _ _ _ _ s _ _ =>
    intro _ out hr c hc hsp
    cases hr
    have := escape_no_special s c hc
    simp only [isSpecial, Bool.or_eq_true, beq_iff_eq] at hsp
    rcases hsp with ((h1 | h1) | h1) | h1 <;> subst h1 <;> simp_all
  | var_stringify_error => intro _ out hr; cases hr
  | unsecure_unresolved => intro _ out hr; cases hr
  | unsecure_ok => intro hs; exact absurd hs (by simp [JSafe, NoUnsecureNode])
  | unsecure_stringify_error => intro _ out hr; cases hr
  | if_unresolved => intro _ out hr; cases hr
  | if_then _ _ _ t b _ _ _ _ _ ih =>
    intro hs out hr c hc hsp
    have hs' : NoUnsecureNodes t := by
      simp only [JSafe, NoUnsecureNode] at hs
      exact hs.1
    rcases ih hs' out hr c hc hsp with h | h
    · refine Or.inl ?_
      simp only [JChars, textCharsNode, List.mem_append]
      exact Or.inl h
    · exact Or.inr h
  | if_else _ _ _ t b _ _ _ _ _ ih =>
    intro hs out hr c hc hsp
    have hs' : NoUnsecureNodes b := by
      simp only [JSafe, NoUnsecureNode, NoUnsecureOpt] at hs
      exact hs.2
    rcases ih hs' out hr c hc hsp with h | h
    · refine Or.inl ?_
      simp only [JChars, textCharsNode, textCharsOpt, List.mem_append]
      exact Or.inr h
    · exact Or.inr h
  | if_empty =>
    intro _ out hr c hc _
    cases hr
    simp at hc
  | unless_unresolved => intro _ out hr; cases hr
  | unless_skip =>
    intro _ out hr c hc _
    cases hr
    simp at hc
  | unless_body _ _ _ body _ _ _ _ _ ih =>
    intro hs out hr c hc hsp
    rcases ih hs out hr c hc hsp with h | h
    · exact Or.inl (by simpa [JChars, textCharsNode] using h)
    · exact Or.inr h
  | each_unresolved => intro _ out hr; cases hr
  | each_not_array => intro _ out hr; cases hr
  | each_items _ _ _ name body items _ _ _ ih =>
    intro hs out hr c hc hsp
    rcases ih hs out hr c hc hsp with h | h
    · exact Or.inl (by simpa [JChars, textCharsNode] using h)
    · exact Or.inr h
  | include_cycle => intro _ out hr; cases hr
  | include_missing => intro _ out hr; cases hr
  | include_syntax => intro _ out hr; cases hr
  | include_args_error => intro _ out hr; cases hr
  | include_ok stack env name args src body bound r hc hl hb ha hr' ih =>
    intro _ out hr c hc' hsp
    have hsafe := hps name src body (lookup_mem_pair ps name src hl) hb
    rcases ih hsafe out hr c hc' hsp with h | h
    · exact Or.inr ⟨name, src, body, lookup_mem_pair ps name src hl, hb, h⟩
    · exact Or.inr h
  | nodes_nil =>
    intro _ out hr c hc _
    cases hr
    simp at hc
  | nodes_cons_ok _ _ n ns a b _ _ ih1 ih2 =>
    intro hs out hr c hc hsp
    cases hr
    simp only [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · rcases ih1 hs.1 a rfl c hc hsp with h | h
      · exact Or.inl (by simp [JChars, textCharsNodes]; exact Or.inl (by simpa [JChars] using h))
      · exact Or.inr h
    · rcases ih2 hs.2 b rfl c hc hsp with h | h
      · exact Or.inl (by simp [JChars, textCharsNodes]; exact Or.inr (by simpa [JChars] using h))
      · exact Or.inr h
  | nodes_cons_head_error => intro _ out hr; cases hr
  | nodes_cons_tail_error => intro _ out hr; cases hr
  | each_nil =>
    intro _ out hr c hc _
    cases hr
    simp at hc
  | each_shadow => intro _ out hr; cases hr
  | each_cons_ok _ _ name body it its a b _ _ _ ih1 ih2 =>
    intro hs out hr c hc hsp
    cases hr
    simp only [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · rcases ih1 hs a rfl c hc hsp with h | h
      · exact Or.inl (by simpa [JChars] using h)
      · exact Or.inr h
    · rcases ih2 hs b rfl c hc hsp with h | h
      · exact Or.inl (by simpa [JChars] using h)
      · exact Or.inr h
  | each_cons_head_error => intro _ out hr; cases hr
  | each_cons_tail_error => intro _ out hr; cases hr

/-! ### 合成：節点の列の評価は、前半と後半の評価の合成である -/

/-- 前半と後半のそれぞれの結果から、全体の結果が決まる。前半がエラーなら、後半は評価されない。 -/
theorem evalNodes_append {ps : List (String × String)} {stack : List String} {env : Env}
    {a b : List Node} {ra rb : Except Error String}
    (h1 : EvalNodes ps stack env a ra) (h2 : EvalNodes ps stack env b rb) :
    EvalNodes ps stack env (a ++ b) (do let x ← ra; let y ← rb; pure (x ++ y)) := by
  have hf : remaining ps stack < remaining ps stack + 1 := Nat.lt_succ_self _
  rw [← renderLevel_iff_eval ps _ stack env (a ++ b) _ hf]
  have e1 := (renderLevel_iff_eval ps _ stack env a ra hf).mpr h1
  have e2 := (renderLevel_iff_eval ps _ stack env b rb hf).mpr h2
  show renderNodes _ env (a ++ b) = _
  rw [renderNodes_append]
  have e1' : renderNodes _ env a = ra := e1
  have e2' : renderNodes _ env b = rb := e2
  rw [e1', e2']

/-- テキストだけの列は、そのテキストの連結になる。 -/
theorem evalNodes_texts (ps : List (String × String)) (stack : List String) (env : Env)
    (ss : List String) : EvalNodes ps stack env (ss.map Node.text) (.ok (String.join ss)) := by
  induction ss with
  | nil => exact Eval.nodes_nil _ _
  | cons s ss ih =>
    have := Eval.nodes_cons_ok stack env (.text s) (ss.map Node.text) s (String.join ss)
      (Eval.text _ _ _) ih
    simpa [String.join_cons] using this

/-! ### 段階：エラーがどの段階で起きるか -/

/-- 構文エラーは、字句規則と文法に合わない入力か、評価の途中で読み込んだパーシャルの構文エラーである。
どちらでもなければ、構文エラーにならない。 -/
theorem render_parse_error_cases {src : String} {data : Value} {ps : List (String × String)}
    (h : render src data ps = .error .parse) :
    (¬ ∃ nodes, Loads src nodes) ∨
      ∃ nodes kvs, Loads src nodes ∧ data = .obj kvs ∧ data.validRoot = true ∧
        EvalNodes ps [] { root := kvs } nodes (.error .parse) := by
  have hs := (render_iff src data ps _).mp h
  generalize ho : (Outcome.error Error.parse) = o at hs
  cases hs with
  | reject hn => exact Or.inl hn
  | bad_data nodes hl hd => cases ho
  | run nodes kvs r hl hd hv he =>
    right
    refine ⟨nodes, kvs, hl, hd, hv, ?_⟩
    cases r with
    | ok out => simp [toOutcome] at ho
    | error e =>
      simp [toOutcome] at ho
      subst ho
      exact he

/-- 入力データの不正（連想配列でない、禁じられた値を含む）による型エラーは、構文が正しければ必ず起き、
評価には進まない。 -/
theorem render_data_error {src : String} {data : Value} {ps : List (String × String)}
    {nodes : List Node} (hl : Loads src nodes) (hd : data.validRoot = false) :
    render src data ps = .error .type :=
  (render_iff src data ps _).mpr (RenderSpec.bad_data nodes hl hd)

/-! ### `if` と `unless` の双対（§4.5.1） -/

/-- 同じ値に対して、`if`（`else` なし）と `unless` は、本体の評価と空の出力を、入れ替えた形になる。 -/
theorem if_unless_dual {ps : List (String × String)} {stack : List String} {env : Env}
    {p : Path} {v : Value} {body : List Node} {r : Except Error String}
    (hv : env.resolve p = .ok v) (hb : EvalNodes ps stack env body r) :
    (v.truthy = true → EvalNode ps stack env (.ifN p body none) r ∧
        EvalNode ps stack env (.unlessN p body) (.ok "")) ∧
    (v.truthy = false → EvalNode ps stack env (.ifN p body none) (.ok "") ∧
        EvalNode ps stack env (.unlessN p body) r) :=
  ⟨fun ht => ⟨Eval.if_then _ _ _ _ _ _ _ hv ht hb, Eval.unless_skip _ _ _ _ _ hv ht⟩,
    fun ht => ⟨Eval.if_empty _ _ _ _ _ hv ht, Eval.unless_body _ _ _ _ _ _ hv ht hb⟩⟩

/-! ### `each` の反復の順序（§4.5.2） -/

/-- 反復は左から右へ行われ、最初のエラーで止まる：先頭の反復がエラーなら、残りの反復は評価されない。 -/
theorem each_first_error {ps : List (String × String)} {stack : List String} {env : Env}
    {name : String} {body : List Node} {it : Value} {its : List Value} {e : Error}
    {r : Except Error String} (hb : env.binds name = false)
    (h1 : EvalNodes ps stack { env with scopes := [(name, it)] :: env.scopes } body (.error e))
    (hr : Eval ps stack env (.each name body (it :: its)) r) : r = .error e := by
  have hf : remaining ps stack < remaining ps stack + 1 := Nat.lt_succ_self _
  have := Eval.each_cons_head_error stack env name body it its e hb h1
  have i1 := eval_impl ps this (remaining ps stack) hf
  have i2 := eval_impl ps hr (remaining ps stack) hf
  simp only [Impl] at i1 i2
  rw [← i1, ← i2]

/-! ### スコープ（§5） -/

/-- 節点の列の評価の分解：先頭がエラーならそのエラー、そうでなければ、先頭の出力と、残りの評価の結果を連結する。
残りの節点は、先頭の節点と同じ環境（`env`）と同じ呼び出し中の名前（`stack`）で評価される。したがって、
先頭の節点が導入する束縛（`each` の反復変数、`include` の引数）は、残りの節点からは見えない。 -/
theorem evalNodes_cons_inv {ps : List (String × String)} {stack : List String} {env : Env}
    {n : Node} {ns : List Node} {r : Except Error String}
    (h : EvalNodes ps stack env (n :: ns) r) :
    (∃ e, EvalNode ps stack env n (.error e) ∧ r = .error e) ∨
    (∃ a, EvalNode ps stack env n (.ok a) ∧
      ∃ rt, EvalNodes ps stack env ns rt ∧ r = (rt.map (a ++ ·))) := by
  generalize hj : Judge.nodes (n :: ns) = j at h
  cases h with
  | nodes_cons_ok _ _ n' ns' a b h1 h2 =>
    cases hj
    exact Or.inr ⟨a, h1, .ok b, h2, rfl⟩
  | nodes_cons_head_error _ _ n' ns' e h =>
    cases hj
    exact Or.inl ⟨e, h, rfl⟩
  | nodes_cons_tail_error _ _ n' ns' a e h1 h2 =>
    cases hj
    exact Or.inr ⟨a, h1, .error e, h2, rfl⟩
  | _ => cases hj

/-- `include` の引数は、同名の変数に優先する（§5.2、§4.6.2）。 -/
theorem include_arg_wins (env : Env) (bound : List (String × Value)) (k : String) (v : Value)
    (h : assoc k bound = some v) :
    ({ env with scopes := bound :: env.scopes } : Env).lookup k = some v :=
  lookup_scope_before_root env bound k v h

/-- `include` の引数にない名前は、呼び出し元の環境のとおりに解決される（呼び出し元の変数は、
パーシャルから読み取れる、§4.6.2 の 5）。 -/
theorem include_caller_visible (env : Env) (bound : List (String × Value)) (k : String)
    (h : assoc k bound = none) :
    ({ env with scopes := bound :: env.scopes } : Env).lookup k = env.lookup k := by
  simp [Env.lookup, h]

/-! ### エラーの出どころ -/

/-- 未定義参照、シャドーイング違反、Include エラーは、構文と入力データの検査を通ったあとの、評価でしか起きない。 -/
theorem render_eval_error {src : String} {data : Value} {ps : List (String × String)}
    {e : Error} (he : e = .undefinedVariable ∨ e = .shadowing ∨ e = .include)
    (h : render src data ps = .error e) :
    ∃ nodes kvs, Loads src nodes ∧ data = .obj kvs ∧ data.validRoot = true ∧
      EvalNodes ps [] { root := kvs } nodes (.error e) := by
  have hs := (render_iff src data ps _).mp h
  generalize ho : (Outcome.error e) = o at hs
  cases hs with
  | reject hn =>
    cases ho
    rcases he with h | h | h <;> cases h
  | bad_data nodes hl hd =>
    cases ho
    rcases he with h | h | h <;> cases h
  | run nodes kvs r hl hd hv hev =>
    refine ⟨nodes, kvs, hl, hd, hv, ?_⟩
    cases r with
    | ok out => simp [toOutcome] at ho
    | error e' =>
      simp [toOutcome] at ho
      subst ho
      exact hev

end Natsuzora
