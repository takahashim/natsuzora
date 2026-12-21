import Natsuzora.RenderExamples

/-! 解析済みのパーシャルで評価する：`include` を含む `render` の例を、軽く示すための補助。

評価の段で、パーシャルの文字列の字句解析と構文解析を Lean に計算させると、パーシャルが長いほど
計算が急に増える（18 文字のパーシャルで 1.4 GB を超える）。そこで、パーシャルを解析した結果
（`frontErr`）を、値として与える評価器 `renderLevelP` を用意する。`renderLevel` と等しいこと
（`renderLevel_eq_P`）は、一般の定理として一度だけ示す。 -/

namespace Natsuzora

/-- パーシャルの字句解析と構文解析。 -/
def frontErr (src : String) : Except Error (List Node) :=
  match tokenize src with
  | .error e => .error e
  | .ok toks =>
    match parse (applyTrim toks) with
    | some b => .ok b
    | none => .error .parse

/-- すべてのパーシャルを字句解析と構文解析した表（`front` が計算して、例に書き込む）。 -/
def parsedPartials (ps : List (String × String)) : List (String × Except Error (List Node)) :=
  ps.map fun kv => (kv.1, frontErr kv.2)

/-- 解析済みの表に、出力の文脈の検査（§4.7.6）を加える。`includeStep` が評価の途中で行うものと同じ。
例では、この部分を `decide +kernel` で計算する。 -/
def ctxPartials (P : Policy) (pt : List (String × Except Error (List Node))) :
    List (String × Except Error (List Node)) :=
  pt.map fun kv => (kv.1, kv.2.bind fun b => if partialOk P b then .ok b else .error .context)

def includeStepP (pt : List (String × Except Error (List Node)))
    (recur : List String → Env → List Node → Except Error String) (stack : List String) :
    IncludeFn := fun env name args => do
  if stack.contains name then throw .include
  let some r := pt.lookup name | throw .include
  let body ← r
  let bound ← args.mapM fun (k, p) => do pure (k, ← env.resolve p)
  recur (name :: stack) { env with scopes := bound :: env.scopes } body

def renderLevelP (P : Policy) (pt : List (String × Except Error (List Node))) :
    Nat → List String → Env → Html → List Node → Except Error String
  | 0, _, _, _, _ => throw .include
  | n + 1, stack, env, st, nodes =>
    renderNodes P (includeStepP pt (fun sk e ns => renderLevelP P pt n sk e .data ns) stack) env st nodes

theorem lookup_map_parsed (P : Policy) (ps : List (String × String)) (k : String) :
    (ctxPartials P (parsedPartials ps)).lookup k = (ps.lookup k).map fun s =>
      (frontErr s).bind fun b => if partialOk P b then .ok b else .error .context := by
  induction ps with
  | nil => simp [ctxPartials, parsedPartials, List.lookup]
  | cons kv t ih =>
    obtain ⟨a, b⟩ := kv
    simp only [ctxPartials, parsedPartials, List.map_cons, List.map_map, List.lookup] at ih ⊢
    split <;> simp_all

theorem includeStep_eq_P (P : Policy) (ps : List (String × String))
    (recur : List String → Env → List Node → Except Error String) (stack : List String) :
    includeStep P ps recur stack = includeStepP (ctxPartials P (parsedPartials ps)) recur stack := by
  funext env name args
  unfold includeStep includeStepP
  by_cases hs : stack.contains name = true
  · have hs' : name ∈ stack := by simpa using hs
    simp [hs', throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · have hs' : name ∉ stack := by simpa using hs
    rw [lookup_map_parsed]
    cases hl : ps.lookup name with
    | none => simp [hs', throw, throwThe, MonadExceptOf.throw]
    | some src =>
      cases ht : tokenize src with
      | error e =>
        simp [hs', ht, frontErr, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      | ok toks =>
        cases hp : parse (applyTrim toks) with
        | none =>
          simp [hs', ht, hp, frontErr, throw, throwThe, MonadExceptOf.throw, bind,
            Except.bind, pure, Except.pure]
        | some b =>
          cases hk : partialOk P b <;>
            simp [hs', ht, hp, hk, frontErr, Except.bind, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
              pure, Except.pure]

theorem renderLevel_eq_P (P : Policy) (ps : List (String × String)) :
    ∀ (n : Nat) (stack : List String) (env : Env) (st : Html) (nodes : List Node),
      renderLevel P ps n stack env st nodes =
        renderLevelP P (ctxPartials P (parsedPartials ps)) n stack env st nodes := by
  intro n
  induction n with
  | zero => intro stack env st nodes; rfl
  | succ n ih =>
    intro stack env st nodes
    simp only [renderLevel, renderLevelP]
    have hrec : (fun sk e ns => renderLevel P ps n sk e .data ns) =
        fun sk e ns => renderLevelP P (ctxPartials P (parsedPartials ps)) n sk e .data ns := by
      funext sk e ns
      exact ih sk e .data ns
    rw [hrec, includeStep_eq_P]

theorem render_ok_of_frontP {P : Policy} (src : String) (kvs : List (String × Value))
    (ps : List (String × String)) (nodes : List Node) (out : String)
    (pt : List (String × Except Error (List Node))) (hf : frontEnd src = some nodes)
    (hk : (analyzeNodes P .data nodes).isNone = false)
    (hv : (Value.obj kvs).validRoot = true) (hpt : parsedPartials ps = pt)
    (he : renderLevelP P (ctxPartials P pt) (ps.length + 1) [] { root := kvs } .data nodes = .ok out) :
    render src (.obj kvs) ps P = .ok out := by
  subst hpt
  apply render_ok_of_front src kvs ps nodes out hf hk hv
  rw [renderLevel_eq_P]
  simpa [parsedPartials] using he

theorem render_error_of_frontP {P : Policy} (src : String) (kvs : List (String × Value))
    (ps : List (String × String)) (nodes : List Node) (err : Error)
    (pt : List (String × Except Error (List Node))) (hf : frontEnd src = some nodes)
    (hk : (analyzeNodes P .data nodes).isNone = false)
    (hv : (Value.obj kvs).validRoot = true) (hpt : parsedPartials ps = pt)
    (he : renderLevelP P (ctxPartials P pt) (ps.length + 1) [] { root := kvs } .data nodes = .error err) :
    render src (.obj kvs) ps P = .error err := by
  subst hpt
  apply render_error_of_front src kvs ps nodes err hf hk hv
  rw [renderLevel_eq_P]
  simpa [parsedPartials] using he

/-- `include` を含む例：節点の列 `n` と、解析済みのパーシャルの表 `pt` を、値として与える。 -/
macro "render_stageP " n:term:max pt:term:max : tactic =>
  `(tactic| set_option maxRecDepth 4000 in first
    | exact render_context_error_of_front _ _ _ $n (by rfl) (by decide +kernel)
    | exact render_type_error_of_front _ _ _ $n (by rfl) (by decide +kernel) (by decide)
    | exact render_ok_of_frontP _ _ _ $n _ $pt (by rfl) (by decide +kernel) (by decide) (by rfl) (by decide +kernel)
    | exact render_error_of_frontP _ _ _ $n _ $pt (by rfl) (by decide +kernel) (by decide) (by rfl) (by decide +kernel))

end Natsuzora
