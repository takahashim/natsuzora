import Natsuzora.RenderExamples

/-! `include` の展開：循環する `include` の例を、計算させずに示す。

循環する `include` の例を `rfl` で評価させると、再帰の展開が絡んで、メモリが数 GB に膨らむ。
`include` を 1 回分展開する規則を定理にして、その規則を `rw` で当てる。
（`show` や `exact` で、`renderNode` の定義を展開しながら照合させると、同じように重くなる。
`renderNode_includeN` を `rw` で使うこと。） -/

namespace Natsuzora

theorem renderNode_includeN (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (name : String)
    (args : List (String × Path)) :
    renderNode P inc env st (.includeN name args) = inc env name args := rfl

/-- `include` の 1 回分：呼び出し中でなく、パーシャルがあり、その本体の字句解析と構文解析が通り、
本体の出力の文脈の解析が通り、引数が評価できれば、本体を、引数を束縛したスコープで評価する（§4.6.2.1）。 -/
theorem includeStep_run (P : Policy) (ps : List (String × String))
    (recur : List String → Env → List Node → Except Error String) (stack : List String)
    (env : Env) (name : String) (args : List (String × Path)) (src : String) (body : List Node)
    (bound : List (String × Value)) (hstack : stack.contains name = false)
    (hlook : ps.lookup name = some src) (hbody : frontEnd src = some body) (hk : partialOk P body = true)
    (hargs : (args.mapM fun x => do
      let l ← env.resolve x.snd
      pure (x.fst, l)) = .ok bound) :
    includeStep P ps recur stack env name args =
      recur (name :: stack) { env with scopes := bound :: env.scopes } body := by
  unfold frontEnd at hbody
  cases ht : tokenize src with
  | error e => rw [ht] at hbody; simp at hbody
  | ok toks =>
    rw [ht] at hbody
    have hstack' : name ∉ stack := by simpa using hstack
    simp only [bind, Except.bind, pure, Except.pure] at hargs
    simp [includeStep, hstack', hlook, ht, hbody, hk, bind, Except.bind, pure, Except.pure]
    rw [hargs]

/-- §4.6.3：`/a` が自分自身を `include` すると、循環参照になる。 -/
example : render "{[!include /a ]}" (.obj []) [("/a", "{[!include /a ]}")] = .error .include := by
  apply render_error_of_front "{[!include /a ]}" [] _ [Node.includeN "/a" []] _ (by rfl) (by rfl)
    (by decide)
  rw [renderLevel_succ, renderNodes_single, renderNode_includeN]
  rw [includeStep_run _ _ _ [] _ "/a" [] "{[!include /a ]}" [Node.includeN "/a" []] [] (by rfl)
    (by rfl) (by rfl) (by rfl) (by rfl)]
  exact include_cycle _ _ 0 ["/a"] _ _ "/a" [] (by simp)

end Natsuzora
