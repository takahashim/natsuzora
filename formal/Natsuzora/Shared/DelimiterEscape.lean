import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `tests/delimiter_escape.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- basic delimiter escape -/
example : render "{[{]}" (.obj []) [] = .ok "{[" := by
  render_stage [Natsuzora.Node.text "{["]

/-- escape in text -/
example : render "Use {[{]} to start a tag" (.obj []) [] = .ok "Use {[ to start a tag" := by
  render_stage [Natsuzora.Node.text "Use {[ to start a tag"]

/-- escape at start -/
example : render "{[{]}hello" (.obj []) [] = .ok "{[hello" := by
  render_stage [Natsuzora.Node.text "{[hello"]

/-- escape at end -/
example : render "hello{[{]}" (.obj []) [] = .ok "hello{[" := by
  render_stage [Natsuzora.Node.text "hello{["]

/-- multiple escapes -/
example : render "{[{]} and {[{]}" (.obj []) [] = .ok "{[ and {[" := by
  render_stage [Natsuzora.Node.text "{[ and {["]

/-- consecutive escapes -/
example : render "{[{]}{[{]}" (.obj []) [] = .ok "{[{[" := by
  render_stage [Natsuzora.Node.text "{[{["]

/-- escape with variable -/
example : render "Syntax: {[{]} name ]} outputs {[ name ]}" (.obj [("name", .str "Alice")]) [] = .ok "Syntax: {[ name ]} outputs Alice" := by
  render_stage [Natsuzora.Node.text "Syntax: {[ name ]} outputs ", Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none)]

/-- escape before tag -/
example : render "{[{]}{[ name ]}" (.obj [("name", .str "test")]) [] = .ok "{[test" := by
  render_stage [Natsuzora.Node.text "{[", Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none)]

/-- escape after tag -/
example : render "{[ name ]}{[{]}" (.obj [("name", .str "test")]) [] = .ok "test{[" := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none), Natsuzora.Node.text "{["]

/-- escape between tags -/
example : render "{[ a ]}{[{]}{[ b ]}" (.obj [("a", .str "X"), ("b", .str "Y")]) [] = .ok "X{[Y" := by
  render_stage [Natsuzora.Node.var ["a"] (Natsuzora.Modifier.none), Natsuzora.Node.text "{[", Natsuzora.Node.var ["b"] (Natsuzora.Modifier.none)]

/-- escape inside if block -/
example : render "{[#if show]}{[{]}{[/if]}" (.obj [("show", .bool true)]) [] = .ok "{[" := by
  render_stage [Natsuzora.Node.ifN ["show"] [Natsuzora.Node.text "{["] none]

/-- escape inside each block -/
example : render "{[#each items as item]}{[{]}{[ item ]}{[/each]}" (.obj [("items", .arr [.str "a", .str "b"])]) [] = .ok "{[a{[b" := by
  render_stage [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.text "{[", Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none)]]

end Natsuzora
