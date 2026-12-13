import Natsuzora.Spec.Types
/-! エラーの型（spec.md §6）。`spec/formal.md` の「形式仕様の書き方」を参照。 -/

namespace Natsuzora

/-- difftest の正規名。 -/
def Error.name : Error → String
  | .parse => "ParseError"
  | .undefinedVariable => "UndefinedVariable"
  | .type => "TypeError"
  | .shadowing => "ShadowingError"
  | .include => "IncludeError"
  | .context => "ContextError"

end Natsuzora
