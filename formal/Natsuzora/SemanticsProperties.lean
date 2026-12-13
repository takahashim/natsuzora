import Natsuzora.SemanticsProofs
import Natsuzora.TrimSpec

/-! 参照仕様から導く、すべての入力についての性質（`spec/formal.md` の E4）。

`Semantics.lean` の関係と、`SemanticsProofs.lean` の一致（`render_iff`、`renderLevel_iff_eval`）から導く。 -/

namespace Natsuzora

variable {P : Policy}

/-! ### 決定性と全域性 -/

/-- `render` の参照仕様は決定的である：同じ入力に、結果は 1 つ。 -/
theorem renderSpec_deterministic {src : String} {data : Value} {ps : List (String × String)}
    {o1 o2 : Outcome} (h1 : RenderSpecF P src data ps o1) (h2 : RenderSpecF P src data ps o2) :
    o1 = o2 := by
  rw [← (render_iff src data ps P o1).mpr h1, ← (render_iff src data ps P o2).mpr h2]

/-- 全域である：どの入力にも、結果がある。 -/
theorem renderSpec_total (src : String) (data : Value) (ps : List (String × String)) :
    ∃ o, RenderSpecF P src data ps o :=
  ⟨render src data ps P, (render_iff src data ps P _).mp rfl⟩

/-- 節点の列の評価は、決定的である（燃料が足りる範囲で、実装の関数と一致するため）。 -/
theorem evalNodes_deterministic {ps : List (String × String)} {stack : List String} {env : Env} {st : Html}
    {nodes : List Node} {r1 r2 : Except Error String} (h1 : EvalNodesF P ps stack env st nodes r1)
    (h2 : EvalNodesF P ps stack env st nodes r2) : r1 = r2 := by
  have hf : remaining ps stack < remaining ps stack + 1 := Nat.lt_succ_self _
  rw [← (renderLevel_iff_eval P ps _ stack env st nodes r1 hf).mpr h1,
    ← (renderLevel_iff_eval P ps _ stack env st nodes r2 hf).mpr h2]

/-! ### 評価の順序（§6） -/

/-- 先頭の節点がエラーになれば、残りの節点が何であっても、そのエラーが結果になる。 -/
theorem eval_first_error {ps : List (String × String)} {stack : List String} {env : Env} {st : Html}
    {n : Node} {ns : List Node} {e : Error} {r : Except Error String}
    (h : EvalNodeF P ps stack env st n (.error e)) (hr : EvalNodesF P ps stack env st (n :: ns) r) :
    r = .error e :=
  evalNodes_deterministic hr (EvalF.nodes_cons_head_error _ _ _ _ _ _ h)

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
  ∃ k src body, (k, src) ∈ ps ∧ LoadsF src body ∧ c ∈ textCharsNodes body

/-- どのパーシャルも、`unsecure` を含まない。 -/
def PartialsSafe (ps : List (String × String)) : Prop :=
  ∀ k src body, (k, src) ∈ ps → LoadsF src body → NoUnsecureNodes body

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
    {stack : List String} {env : Env} {st : Html} {j : Judge} {r : Except Error String}
    (h : EvalF P ps stack env st j r) :
    JSafe j → ∀ out, r = .ok out → ∀ c ∈ out.toList, isSpecial c = true →
      c ∈ JChars j ∨ PartialChars ps c := by
  induction h with
  | text _ _ _ s =>
    intro _ out hr c hc _
    cases hr
    exact Or.inl (by simpa [JChars, textCharsNode] using hc)
  | var_unresolved => intro _ out hr; cases hr
  | var_ok _ _ _ _ _ _ s _ _ =>
    intro _ out hr c hc hsp
    cases hr
    have := escape_no_special s c hc
    simp only [isSpecial, Bool.or_eq_true, beq_iff_eq] at hsp
    rcases hsp with ((h1 | h1) | h1) | h1 <;> subst h1 <;> simp_all
  | var_context => intro _ out hr; cases hr
  | var_stringify_error => intro _ out hr; cases hr
  | unsecure_unresolved => intro _ out hr; cases hr
  | unsecure_ok => intro hs; exact absurd hs (by simp [JSafe, NoUnsecureNode])
  | unsecure_stringify_error => intro _ out hr; cases hr
  | if_unresolved => intro _ out hr; cases hr
  | if_then _ _ _ _ t b _ _ _ _ _ ih =>
    intro hs out hr c hc hsp
    have hs' : NoUnsecureNodes t := by
      simp only [JSafe, NoUnsecureNode] at hs
      exact hs.1
    rcases ih hs' out hr c hc hsp with h | h
    · refine Or.inl ?_
      simp only [JChars, textCharsNode, List.mem_append]
      exact Or.inl h
    · exact Or.inr h
  | if_else _ _ _ _ t b _ _ _ _ _ ih =>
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
  | unless_body _ _ _ _ body _ _ _ _ _ ih =>
    intro hs out hr c hc hsp
    rcases ih hs out hr c hc hsp with h | h
    · exact Or.inl (by simpa [JChars, textCharsNode] using h)
    · exact Or.inr h
  | each_unresolved => intro _ out hr; cases hr
  | each_not_array => intro _ out hr; cases hr
  | each_items _ _ _ _ name body items _ _ _ ih =>
    intro hs out hr c hc hsp
    rcases ih hs out hr c hc hsp with h | h
    · exact Or.inl (by simpa [JChars, textCharsNode] using h)
    · exact Or.inr h
  | include_cycle => intro _ out hr; cases hr
  | include_missing => intro _ out hr; cases hr
  | include_syntax => intro _ out hr; cases hr
  | include_args_error => intro _ out hr; cases hr
  | include_context => intro _ out hr; cases hr
  | include_ok stack env _ name args src body bound r hc hl hb hk ha hr' ih =>
    intro _ out hr c hc' hsp
    have hsafe := hps name src body (lookup_mem_pair ps name src hl) hb
    rcases ih hsafe out hr c hc' hsp with h | h
    · exact Or.inr ⟨name, src, body, lookup_mem_pair ps name src hl, hb, h⟩
    · exact Or.inr h
  | nodes_nil =>
    intro _ out hr c hc _
    cases hr
    simp at hc
  | nodes_cons_ok _ _ _ n ns a b _ _ ih1 ih2 =>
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
  | each_cons_ok _ _ _ name body it its a b _ _ _ ih1 ih2 =>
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

/-- 前半と後半のそれぞれの結果から、全体の結果が決まる。前半がエラーなら、後半は評価されない。
後半は、前半の出力を読んだあとの文脈（§4.7）で評価する。 -/
theorem evalNodes_append {ps : List (String × String)} {stack : List String} {env : Env} {st : Html}
    {a b : List Node} {x : String} {rb : Except Error String}
    (h1 : EvalNodesF P ps stack env st a (.ok x)) (h2 : EvalNodesF P ps stack env (afterNodes P st a) b rb) :
    EvalNodesF P ps stack env st (a ++ b) (rb.map (x ++ ·)) := by
  have hf : remaining ps stack < remaining ps stack + 1 := Nat.lt_succ_self _
  rw [← renderLevel_iff_eval P ps _ stack env st (a ++ b) _ hf]
  have e1 := (renderLevel_iff_eval P ps _ stack env st a _ hf).mpr h1
  have e2 := (renderLevel_iff_eval P ps _ stack env (afterNodes P st a) b rb hf).mpr h2
  show renderNodes P _ env st (a ++ b) = _
  rw [renderNodes_append]
  have e1' : renderNodes P _ env st a = .ok x := e1
  have e2' : renderNodes P _ env (afterNodes P st a) b = rb := e2
  rw [e1']
  simp only [bind, Except.bind]
  rw [e2']
  cases rb <;> rfl

/-- 前半がエラーなら、後半は評価されず、そのエラーが全体の結果になる。 -/
theorem evalNodes_append_error {ps : List (String × String)} {stack : List String} {env : Env}
    {st : Html} {a b : List Node} {e : Error}
    (h1 : EvalNodesF P ps stack env st a (.error e)) :
    EvalNodesF P ps stack env st (a ++ b) (.error e) := by
  have hf : remaining ps stack < remaining ps stack + 1 := Nat.lt_succ_self _
  rw [← renderLevel_iff_eval P ps _ stack env st (a ++ b) _ hf]
  have e1 := (renderLevel_iff_eval P ps _ stack env st a _ hf).mpr h1
  show renderNodes P _ env st (a ++ b) = _
  rw [renderNodes_append]
  have e1' : renderNodes P _ env st a = .error e := e1
  rw [e1']
  rfl

/-- テキストだけの列は、そのテキストの連結になる。 -/
theorem evalNodes_texts (ps : List (String × String)) (stack : List String) (env : Env) (st : Html)
    (ss : List String) : EvalNodesF P ps stack env st (ss.map Node.text) (.ok (String.join ss)) := by
  induction ss generalizing st with
  | nil => exact EvalF.nodes_nil _ _ _
  | cons s ss ih =>
    have := EvalF.nodes_cons_ok stack env st (.text s) (ss.map Node.text) s (String.join ss)
      (EvalF.text _ _ _ _) (ih _)
    simpa [String.join_cons] using this

/-! ### 段階：エラーがどの段階で起きるか -/

/-- 構文エラーは、字句規則と文法に合わない入力か、評価の途中で読み込んだパーシャルの構文エラーである。
どちらでもなければ、構文エラーにならない。 -/
theorem render_parse_error_cases {src : String} {data : Value} {ps : List (String × String)}
    (h : render src data ps P = .error .parse) :
    (¬ ∃ nodes, LoadsF src nodes) ∨
      ∃ nodes kvs, LoadsF src nodes ∧ data = .obj kvs ∧ data.validRoot = true ∧
        EvalNodesF P ps [] { root := kvs } .data nodes (.error .parse) := by
  have hs := (render_iff src data ps P _).mp h
  generalize ho : (Outcome.error Error.parse) = o at hs
  cases hs with
  | reject hn => exact Or.inl hn
  | context => cases ho
  | bad_data nodes hl hk hd => cases ho
  | run nodes kvs r hl hk hd hv he =>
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
    {nodes : List Node} (hl : LoadsF src nodes) (hk : (analyzeNodes P .data nodes).isSome)
    (hd : data.validRoot = false) :
    render src data ps P = .error .type :=
  (render_iff src data ps P _).mpr (RenderSpecF.bad_data nodes hl hk hd)

/-! ### `if` と `unless` の双対（§4.5.1） -/

/-- 同じ値に対して、`if`（`else` なし）と `unless` は、本体の評価と空の出力を、入れ替えた形になる。 -/
theorem if_unless_dual {ps : List (String × String)} {stack : List String} {env : Env} {st : Html}
    {p : Path} {v : Value} {body : List Node} {r : Except Error String}
    (hv : env.resolve p = .ok v) (hb : EvalNodesF P ps stack env st body r) :
    (v.truthy = true → EvalNodeF P ps stack env st (.ifN p body none) r ∧
        EvalNodeF P ps stack env st (.unlessN p body) (.ok "")) ∧
    (v.truthy = false → EvalNodeF P ps stack env st (.ifN p body none) (.ok "") ∧
        EvalNodeF P ps stack env st (.unlessN p body) r) :=
  ⟨fun ht => ⟨EvalF.if_then _ _ _ _ _ _ _ _ hv ht hb, EvalF.unless_skip _ _ _ _ _ _ hv ht⟩,
    fun ht => ⟨EvalF.if_empty _ _ _ _ _ _ hv ht, EvalF.unless_body _ _ _ _ _ _ _ hv ht hb⟩⟩

/-! ### `each` の反復の順序（§4.5.2） -/

/-- 反復は左から右へ行われ、最初のエラーで止まる：先頭の反復がエラーなら、残りの反復は評価されない。 -/
theorem each_first_error {ps : List (String × String)} {stack : List String} {env : Env} {st : Html}
    {name : String} {body : List Node} {it : Value} {its : List Value} {e : Error}
    {r : Except Error String} (hb : env.binds name = false)
    (h1 : EvalNodesF P ps stack { env with scopes := [(name, it)] :: env.scopes } st body (.error e))
    (hr : EvalF P ps stack env st (.each name body (it :: its)) r) : r = .error e := by
  have hf : remaining ps stack < remaining ps stack + 1 := Nat.lt_succ_self _
  have := EvalF.each_cons_head_error stack env st name body it its e hb h1
  have i1 := eval_impl P ps this (remaining ps stack) hf
  have i2 := eval_impl P ps hr (remaining ps stack) hf
  simp only [Impl] at i1 i2
  rw [← i1, ← i2]

/-! ### スコープ（§5） -/

/-- 節点の列の評価の分解：先頭がエラーならそのエラー、そうでなければ、先頭の出力と、残りの評価の結果を連結する。
残りの節点は、先頭の節点と同じ環境（`env`）と同じ呼び出し中の名前（`stack`）で、先頭の出力を読んだあとの
文脈（§4.7）で評価される。したがって、
先頭の節点が導入する束縛（`each` の反復変数、`include` の引数）は、残りの節点からは見えない。 -/
theorem evalNodes_cons_inv {ps : List (String × String)} {stack : List String} {env : Env} {st : Html}
    {n : Node} {ns : List Node} {r : Except Error String}
    (h : EvalNodesF P ps stack env st (n :: ns) r) :
    (∃ e, EvalNodeF P ps stack env st n (.error e) ∧ r = .error e) ∨
    (∃ a, EvalNodeF P ps stack env st n (.ok a) ∧
      ∃ rt, EvalNodesF P ps stack env (afterNode P st n) ns rt ∧ r = (rt.map (a ++ ·))) := by
  generalize hj : Judge.nodes (n :: ns) = j at h
  cases h with
  | nodes_cons_ok _ _ _ n' ns' a b h1 h2 =>
    cases hj
    exact Or.inr ⟨a, h1, .ok b, h2, rfl⟩
  | nodes_cons_head_error _ _ _ n' ns' e h =>
    cases hj
    exact Or.inl ⟨e, h, rfl⟩
  | nodes_cons_tail_error _ _ _ n' ns' a e h1 h2 =>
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
    (h : render src data ps P = .error e) :
    ∃ nodes kvs, LoadsF src nodes ∧ data = .obj kvs ∧ data.validRoot = true ∧
      EvalNodesF P ps [] { root := kvs } .data nodes (.error e) := by
  have hs := (render_iff src data ps P _).mp h
  generalize ho : (Outcome.error e) = o at hs
  cases hs with
  | reject hn =>
    cases ho
    rcases he with h | h | h <;> cases h
  | context =>
    cases ho
    rcases he with h | h | h <;> cases h
  | bad_data nodes hl hk hd =>
    cases ho
    rcases he with h | h | h <;> cases h
  | run nodes kvs r hl hk hd hv hev =>
    refine ⟨nodes, kvs, hl, hd, hv, ?_⟩
    cases r with
    | ok out => simp [toOutcome] at ho
    | error e' =>
      simp [toOutcome] at ho
      subst ho
      exact hev

/-! ### 出力の出自

出力は、3 種類の部品の連結である。テンプレート（かパーシャル）のテキスト、データの文字列を
エスケープしたもの、`unsecure` が出力する、エスケープしないデータの文字列。
`xss_safe` は、`unsecure` がなければ、特別な文字がテキストにしか現れないことを言う。ここでは、出力のすべてが、
この 3 種類のどれかであることを、部品に分けた形で示す。 -/

/-- 出力の部品。 -/
inductive Seg where
  /-- テンプレートかパーシャルのテキスト（そのまま）。 -/
  | text (s : String)
  /-- データの文字列 `s` を、HTML エスケープしたもの。 -/
  | esc (s : String)
  /-- `unsecure` による、エスケープしないデータの文字列。 -/
  | raw (s : String)

/-- 部品が出力する文字列。 -/
def Seg.out : Seg → String
  | .text s => s
  | .esc s => escape s
  | .raw s => s

mutual
  /-- テンプレートに書かれたテキストの文字列。 -/
  def textsNode : Node → List String
    | .text s => [s]
    | .var _ _ => []
    | .unsecure _ => []
    | .ifN _ t e => textsNodes t ++ textsOpt e
    | .unlessN _ body => textsNodes body
    | .eachN _ _ body => textsNodes body
    | .includeN _ _ => []

  def textsNodes : List Node → List String
    | [] => []
    | n :: ns => textsNode n ++ textsNodes ns

  def textsOpt : Option (List Node) → List String
    | none => []
    | some b => textsNodes b
end

def JTexts : Judge → List String
  | .node n => textsNode n
  | .nodes ns => textsNodes ns
  | .each _ body _ => textsNodes body

/-- 読み込めるパーシャルに書かれたテキストの文字列。 -/
def PartialText (ps : List (String × String)) (s : String) : Prop :=
  ∃ k src body, (k, src) ∈ ps ∧ LoadsF src body ∧ s ∈ textsNodes body

/-- 部品が、評価の対象 `j` に対して許される：テキストは、`j` かパーシャルに書かれたもの。
エスケープした部品は、いつでもよい。そのままの部品は、`unsecure` がある場合に限る。 -/
def SegOk (ps : List (String × String)) (j : Judge) : Seg → Prop
  | .text s => s ∈ JTexts j ∨ PartialText ps s
  | .esc _ => True
  | .raw _ => ¬ JSafe j ∨ ¬ PartialsSafe ps

theorem SegOk.mono {ps : List (String × String)} {j j' : Judge}
    (ht : ∀ s ∈ JTexts j, s ∈ JTexts j') (hs : ¬ JSafe j → ¬ JSafe j') {seg : Seg}
    (h : SegOk ps j seg) : SegOk ps j' seg := by
  cases seg with
  | text s => rcases h with h | h; exact Or.inl (ht s h); exact Or.inr h
  | esc s => trivial
  | raw s => rcases h with h | h; exact Or.inl (hs h); exact Or.inr h

theorem join_segs_append (a b : List Seg) :
    String.join ((a ++ b).map Seg.out) = String.join (a.map Seg.out) ++ String.join (b.map Seg.out) := by
  simp [String.join_append]

/-- 出力の出自：出力は、許された部品の連結である。 -/
theorem output_provenance (ps : List (String × String))
    {stack : List String} {env : Env} {st : Html} {j : Judge} {r : Except Error String}
    (h : EvalF P ps stack env st j r) :
    ∀ out, r = .ok out → ∃ segs : List Seg, out = String.join (segs.map Seg.out) ∧
      ∀ seg ∈ segs, SegOk ps j seg := by
  induction h with
  | text _ _ _ s =>
    intro out hr
    cases hr
    exact ⟨[.text s], by simp [Seg.out], by simp [SegOk, JTexts, textsNode]⟩
  | var_unresolved => intro out hr; cases hr
  | var_ok _ _ _ _ _ v s _ _ =>
    intro out hr
    cases hr
    exact ⟨[.esc s], by simp [Seg.out], by simp [SegOk]⟩
  | var_context => intro out hr; cases hr
  | var_stringify_error => intro out hr; cases hr
  | unsecure_unresolved => intro out hr; cases hr
  | unsecure_ok _ _ _ _ v s _ _ =>
    intro out hr
    cases hr
    exact ⟨[.raw s], by simp [Seg.out], by simp [SegOk, JSafe, NoUnsecureNode]⟩
  | unsecure_stringify_error => intro out hr; cases hr
  | if_unresolved => intro out hr; cases hr
  | if_then _ _ _ _ t b _ _ _ _ _ ih =>
    intro out hr
    obtain ⟨segs, ho, hs⟩ := ih out hr
    refine ⟨segs, ho, fun seg hseg => (hs seg hseg).mono ?_ ?_⟩
    · intro s hs'; simp only [JTexts, textsNode, List.mem_append] at hs' ⊢; exact Or.inl hs'
    · intro hn hs'; apply hn; simp only [JSafe, NoUnsecureNode] at hs' ⊢; exact hs'.1
  | if_else _ _ _ _ t b _ _ _ _ _ ih =>
    intro out hr
    obtain ⟨segs, ho, hs⟩ := ih out hr
    refine ⟨segs, ho, fun seg hseg => (hs seg hseg).mono ?_ ?_⟩
    · intro s hs'; simp only [JTexts, textsNode, textsOpt, List.mem_append] at hs' ⊢; exact Or.inr hs'
    · intro hn hs'; apply hn; simp only [JSafe, NoUnsecureNode, NoUnsecureOpt] at hs' ⊢; exact hs'.2
  | if_empty => intro out hr; cases hr; exact ⟨[], by simp, by simp⟩
  | unless_unresolved => intro out hr; cases hr
  | unless_skip => intro out hr; cases hr; exact ⟨[], by simp, by simp⟩
  | unless_body _ _ _ _ body _ _ _ _ _ ih =>
    intro out hr
    obtain ⟨segs, ho, hs⟩ := ih out hr
    exact ⟨segs, ho, fun seg hseg => (hs seg hseg).mono (by simp [JTexts, textsNode])
      (by simp [JSafe, NoUnsecureNode])⟩
  | each_unresolved => intro out hr; cases hr
  | each_not_array => intro out hr; cases hr
  | each_items _ _ _ _ name body items _ _ _ ih =>
    intro out hr
    obtain ⟨segs, ho, hs⟩ := ih out hr
    exact ⟨segs, ho, fun seg hseg => (hs seg hseg).mono (by simp [JTexts, textsNode])
      (by simp [JSafe, NoUnsecureNode])⟩
  | include_cycle => intro out hr; cases hr
  | include_missing => intro out hr; cases hr
  | include_syntax => intro out hr; cases hr
  | include_args_error => intro out hr; cases hr
  | include_context => intro out hr; cases hr
  | include_ok stack env _ name args src body bound r hc hl hb hk ha hr' ih =>
    intro out hr
    obtain ⟨segs, ho, hs⟩ := ih out hr
    refine ⟨segs, ho, fun seg hseg => ?_⟩
    have hmem := lookup_mem_pair ps name src hl
    have := hs seg hseg
    cases seg with
    | text t =>
      rcases this with h | h
      · exact Or.inr ⟨name, src, body, hmem, hb, by simpa [JTexts] using h⟩
      · exact Or.inr h
    | esc _ => trivial
    | raw _ =>
      rcases this with h | h
      · refine Or.inr ?_
        intro hps
        exact h (by simpa [JSafe] using hps name src body hmem hb)
      · exact Or.inr h
  | nodes_nil => intro out hr; cases hr; exact ⟨[], by simp, by simp⟩
  | nodes_cons_ok _ _ _ n ns a b _ _ ih1 ih2 =>
    intro out hr
    cases hr
    obtain ⟨s1, o1, h1⟩ := ih1 a rfl
    obtain ⟨s2, o2, h2⟩ := ih2 b rfl
    refine ⟨s1 ++ s2, by rw [join_segs_append, ← o1, ← o2], fun seg hseg => ?_⟩
    rcases List.mem_append.mp hseg with hs | hs
    · exact (h1 seg hs).mono (by intro t ht; simp [JTexts, textsNodes] at *; exact Or.inl ht)
        (by intro hn hsafe; apply hn; simp only [JSafe, NoUnsecureNodes] at hsafe ⊢; exact hsafe.1)
    · exact (h2 seg hs).mono (by intro t ht; simp [JTexts, textsNodes] at *; exact Or.inr ht)
        (by intro hn hsafe; apply hn; simp only [JSafe, NoUnsecureNodes] at hsafe ⊢; exact hsafe.2)
  | nodes_cons_head_error => intro out hr; cases hr
  | nodes_cons_tail_error => intro out hr; cases hr
  | each_nil => intro out hr; cases hr; exact ⟨[], by simp, by simp⟩
  | each_shadow => intro out hr; cases hr
  | each_cons_ok _ _ _ name body it its a b _ _ _ ih1 ih2 =>
    intro out hr
    cases hr
    obtain ⟨s1, o1, h1⟩ := ih1 a rfl
    obtain ⟨s2, o2, h2⟩ := ih2 b rfl
    refine ⟨s1 ++ s2, by rw [join_segs_append, ← o1, ← o2], fun seg hseg => ?_⟩
    rcases List.mem_append.mp hseg with hs | hs
    · exact (h1 seg hs).mono (by intro t ht; simpa [JTexts] using ht) (by simp [JSafe])
    · exact (h2 seg hs).mono (by intro t ht; simpa [JTexts] using ht) (by simp [JSafe])
  | each_cons_head_error => intro out hr; cases hr
  | each_cons_tail_error => intro out hr; cases hr

/-- 系：`unsecure` を使わなければ、出力は、テキストの部品と、エスケープした部品だけの連結である。
エスケープしない部品（データがそのまま入る部品）は、存在しない。 -/
theorem output_provenance_safe (ps : List (String × String)) (hps : PartialsSafe ps)
    {stack : List String} {env : Env} {st : Html} {j : Judge} {r : Except Error String}
    (h : EvalF P ps stack env st j r) (hj : JSafe j) (out : String) (hr : r = .ok out) :
    ∃ segs : List Seg, out = String.join (segs.map Seg.out) ∧
      ∀ seg ∈ segs, (∃ s, seg = .text s ∧ (s ∈ JTexts j ∨ PartialText ps s)) ∨ ∃ s, seg = .esc s := by
  obtain ⟨segs, ho, hs⟩ := output_provenance ps h out hr
  refine ⟨segs, ho, fun seg hseg => ?_⟩
  have := hs seg hseg
  cases seg with
  | text s => exact Or.inl ⟨s, rfl, this⟩
  | esc s => exact Or.inr ⟨s, rfl⟩
  | raw s =>
    rcases this with h' | h'
    · exact absurd hj h'
    · exact absurd hps h'

/-! ### trim の仕様への依存

参照仕様の `LoadsF` は、`applyTrim`（実装）を使って書いてある。trim の仕様（`trimSpec`、`TrimSpec.lean`）は、
実装とは別の形（2 つの走査）で書いてあり、`applyTrim` と一致する（`applyTrim_eq_trimSpec`）。したがって、
`LoadsF` の trim を `trimSpec` に置き換えても、意味は変わらない。参照仕様は、trim について、実装に依存しない。 -/

theorem loads_iff_trimSpec (src : String) (nodes : List Node) :
    LoadsF src nodes ↔
      ∃ toks : List Tok, WFToksF toks ∧ unlex toks = src.toList ∧ Derives (trimSpec toks) nodes := by
  simp [LoadsF, applyTrim_eq_trimSpec]

end Natsuzora
