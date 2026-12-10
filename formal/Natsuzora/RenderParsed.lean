import Natsuzora.RenderExamples

/-! 解析済みのパーシャルで評価する：`include` を含む `render` の例を、軽く示すための補助。

評価の段で、パーシャルの文字列の字句解析と構文解析を Lean に計算させると、パーシャルが長いほど
計算が急に増える（18 文字のパーシャルで 1.4 GB を超える）。そこで、パーシャルを解析した結果
（`frontErr`）を、値として与える評価器 `renderLevelP` を用意する。`renderLevel` と等しいこと
（`renderLevel_eq_P`）は、一般の定理として一度だけ示す。 -/

namespace Natsuzora

/-- パーシャルの字句解析と構文解析。`includeStep` が評価の途中で行うものと同じ。 -/
def frontErr (src : String) : Except Error (List Node) :=
  match tokenize src with
  | .error e => .error e
  | .ok toks =>
    match parse (applyTrim toks) with
    | some b => .ok b
    | none => .error .parse

/-- すべてのパーシャルを解析した表。 -/
def parsedPartials (ps : List (String × String)) : List (String × Except Error (List Node)) :=
  ps.map fun kv => (kv.1, frontErr kv.2)

def includeStepP (pt : List (String × Except Error (List Node)))
    (recur : List String → Env → List Node → Except Error String) (stack : List String) :
    IncludeFn := fun env name args => do
  if stack.contains name then throw .include
  let some r := pt.lookup name | throw .include
  let body ← r
  let bound ← args.mapM fun (k, p) => do pure (k, ← env.resolve p)
  recur (name :: stack) { env with scopes := bound :: env.scopes } body

def renderLevelP (pt : List (String × Except Error (List Node))) :
    Nat → List String → Env → List Node → Except Error String
  | 0, _, _, _ => throw .include
  | n + 1, stack, env, nodes =>
    renderNodes (includeStepP pt (fun st e ns => renderLevelP pt n st e ns) stack) env nodes

theorem lookup_map_parsed (ps : List (String × String)) (k : String) :
    (parsedPartials ps).lookup k = (ps.lookup k).map frontErr := by
  induction ps with
  | nil => simp [parsedPartials, List.lookup]
  | cons kv t ih =>
    obtain ⟨a, b⟩ := kv
    simp only [parsedPartials, List.map_cons, List.lookup] at ih ⊢
    split <;> simp_all

theorem includeStep_eq_P (ps : List (String × String))
    (recur : List String → Env → List Node → Except Error String) (stack : List String) :
    includeStep ps recur stack = includeStepP (parsedPartials ps) recur stack := by
  funext env name args
  unfold includeStep includeStepP
  by_cases hs : stack.contains name = true
  · have hs' : name ∈ stack := by simpa using hs
    simp [hs', throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · have hs' : name ∉ stack := by simpa using hs
    rw [lookup_map_parsed]
    cases hl : ps.lookup name with
    | none => simp [hs', hl, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    | some src =>
      cases ht : tokenize src with
      | error e =>
        simp [hs', hl, ht, frontErr, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      | ok toks =>
        cases hp : parse (applyTrim toks) with
        | none =>
          simp [hs', hl, ht, hp, frontErr, throw, throwThe, MonadExceptOf.throw, bind,
            Except.bind, pure, Except.pure]
        | some b =>
          simp [hs', hl, ht, hp, frontErr, bind, Except.bind, pure, Except.pure]

theorem renderLevel_eq_P (ps : List (String × String)) :
    ∀ (n : Nat) (stack : List String) (env : Env) (nodes : List Node),
      renderLevel ps n stack env nodes = renderLevelP (parsedPartials ps) n stack env nodes := by
  intro n
  induction n with
  | zero => intro stack env nodes; rfl
  | succ n ih =>
    intro stack env nodes
    simp only [renderLevel, renderLevelP]
    have hrec : (fun st e ns => renderLevel ps n st e ns) =
        fun st e ns => renderLevelP (parsedPartials ps) n st e ns := by
      funext st e ns
      exact ih st e ns
    rw [hrec, includeStep_eq_P]

theorem render_ok_of_frontP (src : String) (kvs : List (String × Value))
    (ps : List (String × String)) (nodes : List Node) (out : String)
    (pt : List (String × Except Error (List Node))) (hf : frontEnd src = some nodes)
    (hv : (Value.obj kvs).validRoot = true) (hpt : parsedPartials ps = pt)
    (he : renderLevelP pt (ps.length + 1) [] { root := kvs } nodes = .ok out) :
    render src (.obj kvs) ps = .ok out := by
  subst hpt
  apply render_ok_of_front src kvs ps nodes out hf hv
  rw [renderLevel_eq_P]
  simpa [parsedPartials] using he

theorem render_error_of_frontP (src : String) (kvs : List (String × Value))
    (ps : List (String × String)) (nodes : List Node) (err : Error)
    (pt : List (String × Except Error (List Node))) (hf : frontEnd src = some nodes)
    (hv : (Value.obj kvs).validRoot = true) (hpt : parsedPartials ps = pt)
    (he : renderLevelP pt (ps.length + 1) [] { root := kvs } nodes = .error err) :
    render src (.obj kvs) ps = .error err := by
  subst hpt
  apply render_error_of_front src kvs ps nodes err hf hv
  rw [renderLevel_eq_P]
  simpa [parsedPartials] using he

/-- `include` を含む例：節点の列 `n` と、解析済みのパーシャルの表 `pt` を、値として与える。 -/
macro "render_stageP " n:term:max pt:term:max : tactic =>
  `(tactic| first
    | exact render_ok_of_frontP _ _ _ $n _ $pt (by rfl) (by decide) (by rfl) (by rfl)
    | exact render_error_of_frontP _ _ _ $n _ $pt (by rfl) (by decide) (by rfl) (by rfl)
    | exact render_type_error_of_front _ _ _ $n (by rfl) (by decide))

end Natsuzora
