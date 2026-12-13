import Natsuzora.Semantics
import Natsuzora.RenderInclude

/-! 実装の評価（`renderLevel`）と参照仕様（`Semantics.lean`）の一致（`spec/formal.md` の E2）。

結論は `renderLevel_iff_eval`。方向は 2 つある：仕様から実装へ（`eval_impl`）と、
実装から仕様へ（`spec_all`）。以降のファイルは、この一致を使って性質を示す。 -/

namespace Natsuzora

/-! ### 読み込み：`LoadsF` と `frontEnd` -/

theorem loads_frontEnd {src : String} {body : List Node} (h : LoadsF src body) :
    frontEnd src = some body := by
  obtain ⟨toks, hw, hu, hd⟩ := h
  have ht := (tokenize_iff src toks).mpr ⟨hw, hu⟩
  have hp := parse_of_derives hd
  simp [frontEnd, ht, hp]

theorem frontEnd_loads {src : String} {body : List Node} (h : frontEnd src = some body) :
    LoadsF src body := by
  unfold frontEnd at h
  cases ht : tokenize src with
  | error e => rw [ht] at h; simp at h
  | ok toks =>
    rw [ht] at h
    obtain ⟨hw, hu⟩ := (tokenize_iff src toks).mp ht
    exact ⟨toks, hw, hu, derives_of_parse h⟩

theorem frontEnd_none_iff (src : String) : frontEnd src = none ↔ ¬ ∃ body, LoadsF src body := by
  constructor
  · intro h ⟨body, hb⟩
    rw [loads_frontEnd hb] at h
    simp at h
  · intro h
    cases hf : frontEnd src with
    | none => rfl
    | some body => exact absurd ⟨body, frontEnd_loads hf⟩ h

/-! ### `include` の各場合 -/

theorem includeStep_cycle (P : Policy) (ps : List (String × String))
    (recur : List String → Env → List Node → Except Error String) (stack : List String)
    (env : Env) (name : String) (args : List (String × Path)) (h : name ∈ stack) :
    includeStep P ps recur stack env name args = .error .include := by
  simp [includeStep, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem includeStep_missing (P : Policy) (ps : List (String × String))
    (recur : List String → Env → List Node → Except Error String) (stack : List String)
    (env : Env) (name : String) (args : List (String × Path)) (hc : name ∉ stack)
    (hl : ps.lookup name = none) : includeStep P ps recur stack env name args = .error .include := by
  simp [includeStep, hc, hl, throw, throwThe, MonadExceptOf.throw]

theorem includeStep_syntax (P : Policy) (ps : List (String × String))
    (recur : List String → Env → List Node → Except Error String) (stack : List String)
    (env : Env) (name : String) (args : List (String × Path)) (src : String) (hc : name ∉ stack)
    (hl : ps.lookup name = some src) (hf : frontEnd src = none) :
    includeStep P ps recur stack env name args = .error .parse := by
  unfold frontEnd at hf
  cases ht : tokenize src with
  | error e =>
    have := tokenize_error_parse src e ht
    subst this
    simp [includeStep, hc, hl, ht, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  | ok toks =>
    rw [ht] at hf
    simp [includeStep, hc, hl, ht, hf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
      pure, Except.pure]

theorem includeStep_args_error (P : Policy) (ps : List (String × String))
    (recur : List String → Env → List Node → Except Error String) (stack : List String)
    (env : Env) (name : String) (args : List (String × Path)) (src : String) (body : List Node)
    (e : Error) (hc : name ∉ stack) (hl : ps.lookup name = some src)
    (hf : frontEnd src = some body) (hk : partialOk P body = true)
    (ha : (args.mapM fun x => do
      let l ← env.resolve x.snd
      pure (x.fst, l)) = .error e) :
    includeStep P ps recur stack env name args = .error e := by
  unfold frontEnd at hf
  cases ht : tokenize src with
  | error e' => rw [ht] at hf; simp at hf
  | ok toks =>
    rw [ht] at hf
    simp only [bind, Except.bind, pure, Except.pure] at ha
    simp [includeStep, hc, hl, ht, hf, hk, bind, Except.bind, pure, Except.pure]
    rw [ha]

theorem includeStep_context (P : Policy) (ps : List (String × String))
    (recur : List String → Env → List Node → Except Error String) (stack : List String)
    (env : Env) (name : String) (args : List (String × Path)) (src : String) (body : List Node)
    (hc : name ∉ stack) (hl : ps.lookup name = some src)
    (hf : frontEnd src = some body) (hk : partialOk P body = false) :
    includeStep P ps recur stack env name args = .error .context := by
  unfold frontEnd at hf
  cases ht : tokenize src with
  | error e' => rw [ht] at hf; simp at hf
  | ok toks =>
    rw [ht] at hf
    simp [includeStep, hc, hl, ht, hf, hk, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
      pure, Except.pure]

/-! ### 参照仕様から実装へ -/

/-- `each` の反復（`renderNode` が `eachLoop` に渡す関数で）。 -/
def eachRun (P : Policy) (inc : IncludeFn) (env : Env) (name : String) (body : List Node) (st : Html)
    (items : List Value) : Except Error String :=
  eachLoop (fun e => renderNodes P inc e st body) env name items

theorem renderNode_each (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (p : Path) (name : String)
    (body : List Node) (items : List Value) (h : env.resolve p = .ok (.arr items)) :
    renderNode P inc env st (.eachN p name body) = eachRun P inc env name body (eachEntry P st body) items := by
  unfold renderNode
  simp only [h, bind, Except.bind]
  rfl

theorem eachRun_nil (P : Policy) (inc : IncludeFn) (env : Env) (name : String) (body : List Node) (st : Html) :
    eachRun P inc env name body st [] = .ok "" := by
  rfl

theorem eachRun_shadow (P : Policy) (inc : IncludeFn) (env : Env) (name : String) (body : List Node) (st : Html)
    (it : Value) (its : List Value) (hb : env.binds name = true) :
    eachRun P inc env name body st (it :: its) = .error .shadowing := by
  simp [eachRun, eachLoop, hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem eachRun_cons (P : Policy) (inc : IncludeFn) (env : Env) (name : String) (body : List Node) (st : Html)
    (it : Value) (its : List Value) (hb : env.binds name = false) :
    eachRun P inc env name body st (it :: its) = (do
      let a ← renderNodes P inc { env with scopes := [(name, it)] :: env.scopes } st body
      let b ← eachRun P inc env name body st its
      pure (a ++ b)) := by
  simp [eachRun, eachLoop, hb]

theorem renderNode_unsecure_error (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (p : Path) (e : Error)
    (h : env.resolve p = .error e) : renderNode P inc env st (.unsecure p) = .error e := by
  unfold renderNode; simp only [h, bind, Except.bind]

theorem renderNode_if_error (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (p : Path) (t : List Node)
    (b : Option (List Node)) (e : Error) (h : env.resolve p = .error e) :
    renderNode P inc env st (.ifN p t b) = .error e := by
  unfold renderNode; simp only [h, bind, Except.bind]

theorem renderNode_unless_error (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (p : Path) (body : List Node)
    (e : Error) (h : env.resolve p = .error e) :
    renderNode P inc env st (.unlessN p body) = .error e := by
  unfold renderNode; simp only [h, bind, Except.bind]

theorem renderNode_each_error (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (p : Path) (name : String)
    (body : List Node) (e : Error) (h : env.resolve p = .error e) :
    renderNode P inc env st (.eachN p name body) = .error e := by
  unfold renderNode; simp only [h, bind, Except.bind]

theorem renderNode_each_not_array (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (p : Path) (name : String)
    (body : List Node) (v : Value) (h : env.resolve p = .ok v) (hv : ∀ xs, v ≠ .arr xs) :
    renderNode P inc env st (.eachN p name body) = .error .type := by
  unfold renderNode
  simp only [h, bind, Except.bind]
  cases v with
  | arr xs => exact absurd rfl (hv xs)
  | _ => rfl

/-- 評価の対象ごとの、実装の側の主張。`m` は、`include` の入れ子に使える燃料。 -/
def Impl (P : Policy) (ps : List (String × String)) (m : Nat) (stack : List String) (env : Env) (st : Html) :
    Judge → Except Error String → Prop
  | .node n, r =>
    renderNode P (includeStep P ps (fun sk e ns => renderLevel P ps m sk e .data ns) stack) env st n = r
  | .nodes ns, r =>
    renderNodes P (includeStep P ps (fun sk e ns => renderLevel P ps m sk e .data ns) stack) env st ns = r
  | .each name body items, r =>
    eachRun P (includeStep P ps (fun sk e ns => renderLevel P ps m sk e .data ns) stack) env name body st
      items = r

theorem ctxCheck_ok (P : Policy) (st : Html) (s : String) (hp : varPos st = true) (h : varOk P st s = true) :
    ctxCheck P st s = .ok (escape s) := by
  simp [ctxCheck, hp, h, pure, Except.pure]

theorem ctxCheck_error (P : Policy) (st : Html) (s : String) (h : varPos st = false ∨ varOk P st s = false) :
    ctxCheck P st s = .error .context := by
  rcases h with h | h <;> simp [ctxCheck, h, throw, throwThe, MonadExceptOf.throw]

theorem eval_impl (P : Policy) (ps : List (String × String)) {stack : List String} {env : Env} {st : Html}
    {j : Judge} {r : Except Error String} (h : EvalF P ps stack env st j r) :
    ∀ m, remaining ps stack < m + 1 → Impl P ps m stack env st j r := by
  induction h with
  | text => intro m hf; rfl
  | var_unresolved _ _ _ _ _ _ h => intro m hf; exact var_resolve_error _ _ _ _ _ _ _ h
  | var_ok _ _ _ _ _ _ _ h hs hp hc =>
    intro m hf
    show renderNode _ _ _ _ _ = _
    rw [var_escapes _ _ _ _ _ _ _ _ h hs]
    exact ctxCheck_ok _ _ _ hp hc
  | var_context _ _ _ _ _ _ _ h hs hc =>
    intro m hf
    show renderNode _ _ _ _ _ = _
    rw [var_escapes _ _ _ _ _ _ _ _ h hs]
    exact ctxCheck_error _ _ _ hc
  | var_stringify_error _ _ _ _ _ _ _ h hs => intro m hf; exact var_stringify_error _ _ _ _ _ _ _ _ h hs
  | unsecure_unresolved _ _ _ _ _ h => intro m hf; exact renderNode_unsecure_error _ _ _ _ _ _ h
  | unsecure_ok _ _ _ _ _ _ h hs =>
    intro m hf
    show renderNode _ _ _ _ _ = _
    rw [unsecure_not_escaped _ _ _ _ _ _ h, hs]
  | unsecure_stringify_error _ _ _ _ _ _ h hs =>
    intro m hf
    show renderNode _ _ _ _ _ = _
    rw [unsecure_not_escaped _ _ _ _ _ _ h, hs]
  | if_unresolved _ _ _ _ _ _ _ h => intro m hf; exact renderNode_if_error _ _ _ _ _ _ _ _ h
  | if_then _ _ _ _ _ _ _ _ h ht _ ih =>
    intro m hf
    show renderNode _ _ _ _ _ = _
    rw [if_true_branch _ _ _ _ _ _ _ _ h ht]
    exact ih m hf
  | if_else _ _ _ _ _ _ _ _ h ht _ ih =>
    intro m hf
    show renderNode _ _ _ _ _ = _
    rw [if_false_with_else _ _ _ _ _ _ _ _ h ht]
    exact ih m hf
  | if_empty _ _ _ _ _ _ h ht =>
    intro m hf
    exact if_false_without_else _ _ _ _ _ _ _ h ht
  | unless_unresolved _ _ _ _ _ _ h => intro m hf; exact renderNode_unless_error _ _ _ _ _ _ _ h
  | unless_skip _ _ _ _ _ _ h ht => intro m hf; exact unless_true_branch _ _ _ _ _ _ _ h ht
  | unless_body _ _ _ _ _ _ _ h ht _ ih =>
    intro m hf
    show renderNode _ _ _ _ _ = _
    rw [unless_false_branch _ _ _ _ _ _ _ h ht]
    exact ih m hf
  | each_unresolved _ _ _ _ _ _ _ h => intro m hf; exact renderNode_each_error _ _ _ _ _ _ _ _ h
  | each_not_array _ _ _ _ _ _ _ h hv =>
    intro m hf; exact renderNode_each_not_array _ _ _ _ _ _ _ _ h hv
  | each_items _ _ _ _ _ _ _ _ h _ ih =>
    intro m hf
    show renderNode _ _ _ _ _ = _
    rw [renderNode_each _ _ _ _ _ _ _ _ h]
    exact ih m hf
  | include_cycle _ _ _ _ _ hc =>
    intro m hf
    show renderNode _ _ _ _ _ = _
    rw [renderNode_includeN]
    exact includeStep_cycle _ _ _ _ _ _ _ hc
  | include_missing _ _ _ _ _ hc hl =>
    intro m hf
    show renderNode _ _ _ _ _ = _
    rw [renderNode_includeN]
    exact includeStep_missing _ _ _ _ _ _ _ hc hl
  | include_syntax _ _ _ _ _ src hc hl hn =>
    intro m hf
    show renderNode _ _ _ _ _ = _
    rw [renderNode_includeN]
    exact includeStep_syntax _ _ _ _ _ _ _ src hc hl ((frontEnd_none_iff src).mpr hn)
  | include_context _ _ _ _ _ src body hc hl hb hk =>
    intro m hf
    show renderNode _ _ _ _ _ = _
    rw [renderNode_includeN]
    exact includeStep_context _ _ _ _ _ _ _ src body hc hl (loads_frontEnd hb) hk
  | include_args_error _ _ _ _ _ src body e hc hl hb hk ha =>
    intro m hf
    show renderNode _ _ _ _ _ = _
    rw [renderNode_includeN]
    exact includeStep_args_error _ _ _ _ _ _ _ src body e hc hl (loads_frontEnd hb) hk ha
  | include_ok stack _ _ name args src body bound r hc hl hb hk ha hr ih =>
    intro m hf
    show renderNode _ _ _ _ _ = _
    rw [renderNode_includeN]
    have hstack : stack.contains name = false := by simpa using hc
    have hlt := remaining_lt ps stack name (lookup_mem_names ps name src hl) hstack
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [includeStep_run P ps _ _ _ name args src body bound hstack hl (loads_frontEnd hb) hk ha]
    exact ih k (by omega)
  | nodes_nil => intro m hf; rfl
  | nodes_cons_ok _ _ _ n ns a b h1 h2 ih1 ih2 =>
    intro m hf
    have e1 := ih1 m hf
    have e2 := ih2 m hf
    simp only [Impl] at e1 e2 ⊢
    simp only [renderNodes, e1, e2, bind, Except.bind, pure, Except.pure]
  | nodes_cons_head_error _ _ _ n ns e h ih =>
    intro m hf
    have e1 := ih m hf
    simp only [Impl] at e1 ⊢
    simp only [renderNodes, e1, bind, Except.bind]
  | nodes_cons_tail_error _ _ _ n ns a e h1 h2 ih1 ih2 =>
    intro m hf
    have e1 := ih1 m hf
    have e2 := ih2 m hf
    simp only [Impl] at e1 e2 ⊢
    simp only [renderNodes, e1, e2, bind, Except.bind]
  | each_nil => intro m hf; exact eachRun_nil _ _ _ _ _ _
  | each_shadow _ env _ name body it its hb =>
    intro m hf
    exact eachRun_shadow _ _ _ _ _ _ _ _ hb
  | each_cons_ok _ env _ name body it its a b hb h1 h2 ih1 ih2 =>
    intro m hf
    have e1 := ih1 m hf
    have e2 := ih2 m hf
    simp only [Impl] at e1 e2 ⊢
    rw [eachRun_cons _ _ _ _ _ _ _ _ hb]
    simp [e1, e2, bind, Except.bind, pure, Except.pure]
  | each_cons_head_error _ env _ name body it its e hb h1 ih1 =>
    intro m hf
    have e1 := ih1 m hf
    simp only [Impl] at e1 ⊢
    rw [eachRun_cons _ _ _ _ _ _ _ _ hb]
    simp [e1, bind, Except.bind]
  | each_cons_tail_error _ env _ name body it its a e hb h1 h2 ih1 ih2 =>
    intro m hf
    have e1 := ih1 m hf
    have e2 := ih2 m hf
    simp only [Impl] at e1 e2 ⊢
    rw [eachRun_cons _ _ _ _ _ _ _ _ hb]
    simp [e1, e2, bind, Except.bind]

/-! ### 実装から参照仕様へ -/

/-- `each` の反復：本体の評価が参照仕様に対応するなら、反復全体も対応する。 -/
theorem each_spec (ps : List (String × String)) (P : Policy) (inc : IncludeFn) (stack : List String)
    (name : String) (body : List Node)
    (hbody : ∀ (env' : Env) (st' : Html) (r : Except Error String),
      renderNodes P inc env' st' body = r → EvalF P ps stack env' st' (.nodes body) r) :
    ∀ (items : List Value) (env : Env) (st : Html) (r : Except Error String),
      eachRun P inc env name body st items = r → EvalF P ps stack env st (.each name body items) r := by
  intro items
  induction items with
  | nil =>
    intro env st r h
    rw [eachRun_nil] at h
    subst h
    exact EvalF.each_nil _ _ _ _ _
  | cons it its ih =>
    intro env st r h
    by_cases hb : env.binds name = true
    · rw [eachRun_shadow _ _ _ _ _ _ _ _ hb] at h
      subst h
      exact EvalF.each_shadow _ _ _ _ _ _ _ hb
    · have hb' : env.binds name = false := by simpa using hb
      rw [eachRun_cons _ _ _ _ _ _ _ _ hb'] at h
      cases h1 : renderNodes P inc { env with scopes := [(name, it)] :: env.scopes } st body with
      | error e =>
        rw [h1] at h
        simp only [bind, Except.bind] at h
        subst h
        exact EvalF.each_cons_head_error _ _ _ _ _ _ _ _ hb' (hbody _ _ _ h1)
      | ok a =>
        rw [h1] at h
        simp only [bind, Except.bind] at h
        cases h2 : eachRun P inc env name body st its with
        | error e =>
          rw [h2] at h
          simp only [] at h
          subst h
          exact EvalF.each_cons_tail_error _ _ _ _ _ _ _ _ _ hb' (hbody _ _ _ h1) (ih env _ _ h2)
        | ok b =>
          rw [h2] at h
          simp only [pure, Except.pure] at h
          subst h
          exact EvalF.each_cons_ok _ _ _ _ _ _ _ _ _ hb' (hbody _ _ _ h1) (ih env _ _ h2)

/-- `remaining ps stack = N` のとき、`m` を燃料とする実装の結果は、参照仕様の関係になる。 -/
def SpecAll (P : Policy) (ps : List (String × String)) (N : Nat) : Prop :=
  ∀ (m : Nat) (stack : List String) (env : Env) (st : Html), remaining ps stack = N →
    remaining ps stack < m + 1 →
    (∀ (node : Node) (r : Except Error String),
      Impl P ps m stack env st (.node node) r → EvalF P ps stack env st (.node node) r) ∧
    (∀ (ns : List Node) (r : Except Error String),
      Impl P ps m stack env st (.nodes ns) r → EvalF P ps stack env st (.nodes ns) r)

mutual
  theorem node_spec_aux (P : Policy) (ps : List (String × String)) (m : Nat) (stack : List String) (N : Nat)
      (hN : remaining ps stack = N) (hf : remaining ps stack < m + 1)
      (hS : ∀ N', N' < N → SpecAll P ps N') :
      ∀ (node : Node) (env : Env) (st : Html) (r : Except Error String),
        Impl P ps m stack env st (.node node) r → EvalF P ps stack env st (.node node) r
    | .text s, env, st, r, h => by
      simp only [Impl] at h
      subst h
      exact EvalF.text _ _ _ _
    | .var p mo, env, st, r, h => by
      simp only [Impl] at h
      cases hr : env.resolve p with
      | error e =>
        rw [var_resolve_error _ _ _ _ _ _ _ hr] at h
        subst h
        exact EvalF.var_unresolved _ _ _ _ _ _ hr
      | ok v =>
        cases hs : stringifyWith mo v with
        | error e =>
          rw [var_stringify_error _ _ _ _ _ _ v e hr hs] at h
          subst h
          exact EvalF.var_stringify_error _ _ _ _ _ _ _ hr hs
        | ok s =>
          rw [var_escapes _ _ _ _ _ _ v s hr hs] at h
          by_cases hok : varPos st = true ∧ varOk P st s = true
          · rw [ctxCheck_ok _ _ _ hok.1 hok.2] at h
            subst h
            exact EvalF.var_ok _ _ _ _ _ _ _ hr hs hok.1 hok.2
          · have hno : varPos st = false ∨ varOk P st s = false := by
              cases h1 : varPos st <;> cases h2 : varOk P st s <;> simp_all
            rw [ctxCheck_error _ _ _ hno] at h
            subst h
            exact EvalF.var_context _ _ _ _ _ _ _ hr hs hno
    | .unsecure p, env, st, r, h => by
      simp only [Impl] at h
      cases hr : env.resolve p with
      | error e =>
        rw [renderNode_unsecure_error _ _ _ _ _ _ hr] at h
        subst h
        exact EvalF.unsecure_unresolved _ _ _ _ _ hr
      | ok v =>
        rw [unsecure_not_escaped _ _ _ _ _ v hr] at h
        cases hs : v.stringify with
        | error e =>
          rw [hs] at h
          subst h
          exact EvalF.unsecure_stringify_error _ _ _ _ _ _ hr hs
        | ok s =>
          rw [hs] at h
          subst h
          exact EvalF.unsecure_ok _ _ _ _ _ _ hr hs
    | .ifN p t b, env, st, r, h => by
      simp only [Impl] at h
      cases hr : env.resolve p with
      | error e =>
        rw [renderNode_if_error _ _ _ _ _ _ _ _ hr] at h
        subst h
        exact EvalF.if_unresolved _ _ _ _ _ _ _ hr
      | ok v =>
        by_cases ht : v.truthy = true
        · rw [if_true_branch _ _ _ _ _ v t b hr ht] at h
          exact EvalF.if_then _ _ _ _ _ _ _ _ hr ht
            (nodes_spec_aux P ps m stack N hN hf hS t env st r h)
        · have ht' : v.truthy = false := by simpa using ht
          cases b with
          | none =>
            rw [if_false_without_else _ _ _ _ _ v t hr ht'] at h
            subst h
            exact EvalF.if_empty _ _ _ _ _ _ hr ht'
          | some b' =>
            rw [if_false_with_else _ _ _ _ _ v t b' hr ht'] at h
            exact EvalF.if_else _ _ _ _ _ _ _ _ hr ht'
              (nodes_spec_aux P ps m stack N hN hf hS b' env st r h)
    | .unlessN p body, env, st, r, h => by
      simp only [Impl] at h
      cases hr : env.resolve p with
      | error e =>
        rw [renderNode_unless_error _ _ _ _ _ _ _ hr] at h
        subst h
        exact EvalF.unless_unresolved _ _ _ _ _ _ hr
      | ok v =>
        by_cases ht : v.truthy = true
        · rw [unless_true_branch _ _ _ _ _ v body hr ht] at h
          subst h
          exact EvalF.unless_skip _ _ _ _ _ _ hr ht
        · have ht' : v.truthy = false := by simpa using ht
          rw [unless_false_branch _ _ _ _ _ v body hr ht'] at h
          exact EvalF.unless_body _ _ _ _ _ _ _ hr ht'
            (nodes_spec_aux P ps m stack N hN hf hS body env st r h)
    | .eachN p name body, env, st, r, h => by
      simp only [Impl] at h
      cases hr : env.resolve p with
      | error e =>
        rw [renderNode_each_error _ _ _ _ _ _ _ _ hr] at h
        subst h
        exact EvalF.each_unresolved _ _ _ _ _ _ _ hr
      | ok v =>
        cases v with
        | arr items =>
          rw [renderNode_each _ _ _ _ _ _ _ _ hr] at h
          exact EvalF.each_items _ _ _ _ _ _ _ _ hr
            (each_spec ps P _ stack name body
              (fun env' st' r' h' => nodes_spec_aux P ps m stack N hN hf hS body env' st' r' h')
              items env _ r h)
        | _ =>
          rw [renderNode_each_not_array _ _ _ _ _ _ _ _ hr (by intro xs h; cases h)] at h
          subst h
          exact EvalF.each_not_array _ _ _ _ _ _ _ hr (by intro xs h; cases h)
    | .includeN name args, env, st, r, h => by
      simp only [Impl] at h
      rw [renderNode_includeN] at h
      by_cases hc : name ∈ stack
      · rw [includeStep_cycle _ _ _ _ _ _ _ hc] at h
        subst h
        exact EvalF.include_cycle _ _ _ _ _ hc
      · cases hl : ps.lookup name with
        | none =>
          rw [includeStep_missing _ _ _ _ _ _ _ hc hl] at h
          subst h
          exact EvalF.include_missing _ _ _ _ _ hc hl
        | some src =>
          cases hfe : frontEnd src with
          | none =>
            rw [includeStep_syntax _ _ _ _ _ _ _ src hc hl hfe] at h
            subst h
            exact EvalF.include_syntax _ _ _ _ _ src hc hl ((frontEnd_none_iff src).mp hfe)
          | some body =>
            cases ha : (args.mapM fun (k, p) => do pure (k, ← env.resolve p)) with
            | error e =>
              cases hk : partialOk P body with
              | false =>
                rw [includeStep_context _ _ _ _ _ _ _ src body hc hl hfe hk] at h
                subst h
                exact EvalF.include_context _ _ _ _ _ src body hc hl (frontEnd_loads hfe) hk
              | true =>
                rw [includeStep_args_error _ _ _ _ _ _ _ src body e hc hl hfe hk ha] at h
                subst h
                exact EvalF.include_args_error _ _ _ _ _ src body e hc hl (frontEnd_loads hfe) hk ha
            | ok bound =>
              cases hk : partialOk P body with
              | false =>
                rw [includeStep_context _ _ _ _ _ _ _ src body hc hl hfe hk] at h
                subst h
                exact EvalF.include_context _ _ _ _ _ src body hc hl (frontEnd_loads hfe) hk
              | true =>
              have hstack : stack.contains name = false := by simpa using hc
              have hlt := remaining_lt ps stack name (lookup_mem_names ps name src hl) hstack
              obtain ⟨k, hkm⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
              subst hkm
              rw [includeStep_run P ps _ stack env name args src body bound hstack hl hfe hk ha] at h
              have hfuel : remaining ps (name :: stack) < k + 1 := by omega
              have key := (hS _ (by omega) k (name :: stack)
                { env with scopes := bound :: env.scopes } .data rfl hfuel).2 body r h
              exact EvalF.include_ok _ _ _ _ _ src body bound r hc hl (frontEnd_loads hfe) hk ha key

  theorem nodes_spec_aux (P : Policy) (ps : List (String × String)) (m : Nat) (stack : List String) (N : Nat)
      (hN : remaining ps stack = N) (hf : remaining ps stack < m + 1)
      (hS : ∀ N', N' < N → SpecAll P ps N') :
      ∀ (ns : List Node) (env : Env) (st : Html) (r : Except Error String),
        Impl P ps m stack env st (.nodes ns) r → EvalF P ps stack env st (.nodes ns) r
    | [], env, st, r, h => by
      simp only [Impl] at h
      subst h
      exact EvalF.nodes_nil _ _ _
    | n :: ns, env, st, r, h => by
      simp only [Impl] at h
      cases h1 : renderNode P (includeStep P ps (fun sk e ns => renderLevel P ps m sk e .data ns) stack)
          env st n with
      | error e =>
        simp only [renderNodes, h1, bind, Except.bind] at h
        subst h
        exact EvalF.nodes_cons_head_error _ _ _ _ _ _
          (node_spec_aux P ps m stack N hN hf hS n env st _ h1)
      | ok a =>
        cases h2 : renderNodes P (includeStep P ps (fun sk e ns => renderLevel P ps m sk e .data ns) stack)
            env (afterNode P st n) ns with
        | error e =>
          simp only [renderNodes, h1, h2, bind, Except.bind] at h
          subst h
          exact EvalF.nodes_cons_tail_error _ _ _ _ _ _ _
            (node_spec_aux P ps m stack N hN hf hS n env st _ h1)
            (nodes_spec_aux P ps m stack N hN hf hS ns env _ _ h2)
        | ok b =>
          simp only [renderNodes, h1, h2, bind, Except.bind, pure, Except.pure] at h
          subst h
          exact EvalF.nodes_cons_ok _ _ _ _ _ _ _
            (node_spec_aux P ps m stack N hN hf hS n env st _ h1)
            (nodes_spec_aux P ps m stack N hN hf hS ns env _ _ h2)
end

/-- 全体：`remaining` に関する強い帰納法。 -/
theorem spec_all (P : Policy) (ps : List (String × String)) : ∀ N, SpecAll P ps N := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N hS =>
    intro m stack env st hN hf
    exact ⟨fun node r h => node_spec_aux P ps m stack N hN hf hS node env st r h,
      fun ns r h => nodes_spec_aux P ps m stack N hN hf hS ns env st r h⟩

/-- E2：燃料が足りるとき、実装の評価と参照仕様は、ちょうど一致する。 -/
theorem renderLevel_iff_eval (P : Policy) (ps : List (String × String)) (n : Nat) (stack : List String)
    (env : Env) (st : Html) (nodes : List Node) (r : Except Error String)
    (hf : remaining ps stack < n) :
    renderLevel P ps n stack env st nodes = r ↔ EvalNodesF P ps stack env st nodes r := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  constructor
  · intro h
    exact (spec_all P ps (remaining ps stack) k stack env st rfl hf).2 nodes r h
  · intro h
    exact eval_impl P ps h k hf

/-! ### E3：`render` 全体 -/

theorem render_eq_of_front (P : Policy) (src : String) (kvs : List (String × Value))
    (ps : List (String × String)) (nodes : List Node) (hf : frontEnd src = some nodes)
    (hk : (analyzeNodes P .data nodes).isNone = false)
    (hv : (Value.obj kvs).validRoot = true) :
    render src (.obj kvs) ps P =
      toOutcome (renderLevel P ps (ps.length + 1) [] { root := kvs } .data nodes) := by
  cases he : renderLevel P ps (ps.length + 1) [] { root := kvs } .data nodes with
  | ok out => exact render_ok_of_front src kvs ps nodes out hf hk hv he
  | error err => exact render_error_of_front src kvs ps nodes err hf hk hv he

theorem remaining_nil_lt (ps : List (String × String)) : remaining ps [] < ps.length + 1 := by
  unfold remaining
  have := List.length_filter_le (fun n => !([] : List String).contains n) (ps.map Prod.fst)
  simp at this ⊢
  omega

/-- E3：`render` の結果は、参照仕様（`RenderSpecF`）が定める結果と、ちょうど一致する。 -/
theorem render_iff (src : String) (data : Value) (ps : List (String × String)) (P : Policy) (o : Outcome) :
    render src data ps P = o ↔ RenderSpecF P src data ps o := by
  constructor
  · intro h
    cases hf : frontEnd src with
    | none =>
      have hn := (frontEnd_none_iff src).mp hf
      have := render_parse_error_of_front (P := P) src data ps hf
      rw [this] at h
      subst h
      exact RenderSpecF.reject hn
    | some nodes =>
      have hl := frontEnd_loads hf
      cases hk : analyzeNodes P .data nodes with
      | none =>
        rw [render_context_error_of_front src data ps nodes hf hk] at h
        subst h
        exact RenderSpecF.context nodes hl hk
      | some st0 =>
        have hk1 : (analyzeNodes P .data nodes).isSome = true := by simp [hk]
        have hk2 : (analyzeNodes P .data nodes).isNone = false := by simp [hk]
        by_cases hv : data.validRoot = true
        · cases data with
          | obj kvs =>
            rw [render_eq_of_front P src kvs ps nodes hf hk2 hv] at h
            subst h
            exact RenderSpecF.run nodes kvs _ hl hk1 rfl hv
              ((renderLevel_iff_eval P ps _ [] _ _ nodes _ (remaining_nil_lt ps)).mp rfl)
          | _ => simp [Value.validRoot] at hv
        · have hv' : data.validRoot = false := by simpa using hv
          rw [render_type_error_of_front src data ps nodes hf hk1 hv'] at h
          subst h
          exact RenderSpecF.bad_data nodes hl hk1 hv'
  · intro h
    cases h with
    | reject hn =>
      exact render_parse_error_of_front src data ps ((frontEnd_none_iff src).mpr hn)
    | context nodes hl hk =>
      exact render_context_error_of_front src data ps nodes (loads_frontEnd hl) hk
    | bad_data nodes hl hk hd =>
      exact render_type_error_of_front src data ps nodes (loads_frontEnd hl) hk hd
    | run nodes kvs r hl hk hd hv he =>
      subst hd
      have hk2 : (analyzeNodes P .data nodes).isNone = false := by
        cases h' : analyzeNodes P .data nodes <;> simp_all
      rw [render_eq_of_front P src kvs ps nodes (loads_frontEnd hl) hk2 hv]
      rw [(renderLevel_iff_eval P ps _ [] _ _ nodes r (remaining_nil_lt ps)).mpr he]

end Natsuzora
