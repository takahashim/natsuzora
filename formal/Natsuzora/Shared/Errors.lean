import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `tests/errors.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- undefined variable -/
example : render "{[ unknown ]}" (.obj []) [] = .error .undefinedVariable := by
  render_stage [Natsuzora.Node.var ["unknown"] (Natsuzora.Modifier.none)]

/-- undefined nested path -/
example : render "{[ user.name ]}" (.obj [("user", .obj [])]) [] = .error .undefinedVariable := by
  render_stage [Natsuzora.Node.var ["user", "name"] (Natsuzora.Modifier.none)]

/-- undefined first segment -/
example : render "{[ user.name ]}" (.obj []) [] = .error .undefinedVariable := by
  render_stage [Natsuzora.Node.var ["user", "name"] (Natsuzora.Modifier.none)]

/-- stringify null without modifier -/
example : render "{[ value ]}" (.obj [("value", .null)]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none)]

/-- required modifier with null -/
example : render "{[ value! ]}" (.obj [("value", .null)]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["value"] (Natsuzora.Modifier.required)]

/-- required modifier with empty string -/
example : render "{[ value! ]}" (.obj [("value", .str "")]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["value"] (Natsuzora.Modifier.required)]

/-- stringify boolean true -/
example : render "{[ value ]}" (.obj [("value", .bool true)]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none)]

/-- stringify boolean false -/
example : render "{[ value ]}" (.obj [("value", .bool false)]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none)]

/-- stringify array -/
example : render "{[ value ]}" (.obj [("value", .arr [.int (1), .int (2), .int (3)])]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none)]

/-- stringify object -/
example : render "{[ value ]}" (.obj [("value", .obj [("key", .str "val")])]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none)]

/-- each on non-array string -/
example : render "{[#each items as item]}{[ item ]}{[/each]}" (.obj [("items", .str "not an array")]) [] = .error .type := by
  render_stage [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none)]]

/-- each on non-array integer -/
example : render "{[#each items as item]}{[ item ]}{[/each]}" (.obj [("items", .int (42))]) [] = .error .type := by
  render_stage [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none)]]

/-- each on non-array object -/
example : render "{[#each items as item]}{[ item ]}{[/each]}" (.obj [("items", .obj [("a", .int (1))])]) [] = .error .type := by
  render_stage [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none)]]

/-- each on null -/
example : render "{[#each items as item]}{[ item ]}{[/each]}" (.obj [("items", .null)]) [] = .error .type := by
  render_stage [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none)]]

/-- access property on non-object -/
example : render "{[ value.prop ]}" (.obj [("value", .str "string")]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["value", "prop"] (Natsuzora.Modifier.none)]

/-- access property on integer -/
example : render "{[ value.prop ]}" (.obj [("value", .int (42))]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["value", "prop"] (Natsuzora.Modifier.none)]

/-- access property on array -/
example : render "{[ value.prop ]}" (.obj [("value", .arr [.int (1), .int (2), .int (3)])]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["value", "prop"] (Natsuzora.Modifier.none)]

/-- reserved word if as variable -/
example : render "{[ if ]}" (.obj [("if", .str "test")]) [] = .error .parse := by
  render_stage_fail

/-- reserved word each as variable -/
example : render "{[ each ]}" (.obj [("each", .str "test")]) [] = .error .parse := by
  render_stage_fail

/-- reserved word as as variable -/
example : render "{[ as ]}" (.obj [("as", .str "test")]) [] = .error .parse := by
  render_stage_fail

/-- reserved word true as variable -/
example : render "{[ true ]}" (.obj [("true", .str "test")]) [] = .error .parse := by
  render_stage_fail

/-- reserved word false as variable -/
example : render "{[ false ]}" (.obj [("false", .str "test")]) [] = .error .parse := by
  render_stage_fail

/-- reserved word null as variable -/
example : render "{[ null ]}" (.obj [("null", .str "test")]) [] = .error .parse := by
  render_stage_fail

/-- reserved word in as variable -/
example : render "{[ in ]}" (.obj [("in", .str "test")]) [] = .error .parse := by
  render_stage_fail

/-- reserved word of as variable -/
example : render "{[ of ]}" (.obj [("of", .str "test")]) [] = .error .parse := by
  render_stage_fail

/-- identifier starting with underscore -/
example : render "{[ _private ]}" (.obj [("_private", .str "test")]) [] = .error .parse := by
  render_stage_fail

/-- each item name starting with underscore -/
example : render "{[#each items as _item]}{[ _item ]}{[/each]}" (.obj [("items", .arr [.int (1)])]) [] = .error .parse := by
  render_stage_fail

/-- shadowing error in each -/
example : render "{[#each items as name]}{[ name ]}{[/each]}" (.obj [("items", .arr [.int (1)]), ("name", .str "existing")]) [] = .error .shadowing := by
  render_stage [Natsuzora.Node.eachN ["items"] "name" [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none)]]

/-- whitespace after {[ before # -/
example : render "{[ #if x]}y{[/if]}" (.obj [("x", .bool true)]) [] = .error .parse := by
  render_stage_fail

/-- whitespace after {[ before / -/
example : render "{[#if x]}y{[ /if]}" (.obj [("x", .bool true)]) [] = .error .parse := by
  render_stage_fail

/-- include name with only slash -/
example : render "{[!include / ]}" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- include segment starting with underscore -/
example : render "{[!include /_partial ]}" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- include segment starting with digit -/
example : render "{[!include /123 ]}" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- fractional float not supported -/
example : render "{[ value ]}" (.obj [("value", .float)]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none)]

/-- fractional float in array not supported -/
example : render "{[#each items as item]}{[ item ]}{[/each]}" (.obj [("items", .arr [.int (1), .float, .int (3)])]) [] = .error .type := by
  render_stage [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none)]]

/-- out of range positive integer in if condition -/
example : render "{[#if value]}ok{[/if]}" (.obj [("value", .int (9007199254740992))]) [] = .error .type := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "ok"] none]

/-- out of range negative integer in if condition -/
example : render "{[#if value]}ok{[/if]}" (.obj [("value", .int (-9007199254740992))]) [] = .error .type := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "ok"] none]

/-- unclosed tag open at end of input -/
example : render "a{[" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- unclosed tag open with trim at end of input -/
example : render "a{[-" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- unclosed tag open after delimiter escape -/
example : render "{[{]}{[" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- unreferenced float in the data is rejected -/
example : render "ok" (.obj [("unused", .float)]) [] = .error .type := by
  render_stage [Natsuzora.Node.text "ok"]

/-- syntax error is reported before invalid data -/
example : render "{[ x" (.obj [("a", .float)]) [] = .error .parse := by
  render_stage_fail

end Natsuzora
