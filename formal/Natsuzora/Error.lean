/-! エラーの型（spec.md §6）。`spec/formal.md` の「形式仕様の書き方」を参照。 -/

namespace Natsuzora

/-- spec.md §6 の5分類。`ReservedWordError` は `parse` に含まれる。 -/
inductive Error where
  | parse
  | undefinedVariable
  | type
  | shadowing
  | include
  deriving Repr, DecidableEq

/-- difftest の正規名。 -/
def Error.name : Error → String
  | .parse => "ParseError"
  | .undefinedVariable => "UndefinedVariable"
  | .type => "TypeError"
  | .shadowing => "ShadowingError"
  | .include => "IncludeError"

/-- 評価の結果。`unsupported` は、段階の途中で形式仕様がまだ定義していない入力。 -/
inductive Outcome where
  | ok (output : String)
  | error (e : Error)
  | unsupported
  deriving Repr, DecidableEq

end Natsuzora
