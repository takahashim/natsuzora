import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `tests/unless_block.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- unless false shows body -/
example : render "{[#unless hidden]}visible{[/unless]}" (.obj [("hidden", .bool false)]) [] = .ok "visible" := by
  render_stage [Natsuzora.Node.unlessN ["hidden"] [Natsuzora.Node.text "visible"]]

/-- unless true hides body -/
example : render "{[#unless visible]}hidden{[/unless]}" (.obj [("visible", .bool true)]) [] = .ok "" := by
  render_stage [Natsuzora.Node.unlessN ["visible"] [Natsuzora.Node.text "hidden"]]

/-- unless null shows body -/
example : render "{[#unless value]}shown{[/unless]}" (.obj [("value", .null)]) [] = .ok "shown" := by
  render_stage [Natsuzora.Node.unlessN ["value"] [Natsuzora.Node.text "shown"]]

/-- unless zero shows body -/
example : render "{[#unless count]}no items{[/unless]}" (.obj [("count", .int (0))]) [] = .ok "no items" := by
  render_stage [Natsuzora.Node.unlessN ["count"] [Natsuzora.Node.text "no items"]]

/-- unless empty string shows body -/
example : render "{[#unless name]}anonymous{[/unless]}" (.obj [("name", .str "")]) [] = .ok "anonymous" := by
  render_stage [Natsuzora.Node.unlessN ["name"] [Natsuzora.Node.text "anonymous"]]

/-- unless empty array shows body -/
example : render "{[#unless items]}no items{[/unless]}" (.obj [("items", .arr [])]) [] = .ok "no items" := by
  render_stage [Natsuzora.Node.unlessN ["items"] [Natsuzora.Node.text "no items"]]

/-- unless empty object shows body -/
example : render "{[#unless meta]}no metadata{[/unless]}" (.obj [("meta", .obj [])]) [] = .ok "no metadata" := by
  render_stage [Natsuzora.Node.unlessN ["meta"] [Natsuzora.Node.text "no metadata"]]

/-- unless non-empty string hides body -/
example : render "{[#unless name]}anonymous{[/unless]}" (.obj [("name", .str "Alice")]) [] = .ok "" := by
  render_stage [Natsuzora.Node.unlessN ["name"] [Natsuzora.Node.text "anonymous"]]

/-- unless positive integer hides body -/
example : render "{[#unless count]}zero{[/unless]}" (.obj [("count", .int (5))]) [] = .ok "" := by
  render_stage [Natsuzora.Node.unlessN ["count"] [Natsuzora.Node.text "zero"]]

/-- unless with variable in body -/
example : render "{[#unless hidden]}{[ message ]}{[/unless]}" (.obj [("hidden", .bool false), ("message", .str "Hello")]) [] = .ok "Hello" := by
  render_stage [Natsuzora.Node.unlessN ["hidden"] [Natsuzora.Node.var ["message"] (Natsuzora.Modifier.none)]]

/-- unless with path condition -/
example : render "{[#unless user.banned]}{[ user.name ]}{[/unless]}" (.obj [("user", .obj [("banned", .bool false), ("name", .str "Alice")])]) [] = .ok "Alice" := by
  render_stage [Natsuzora.Node.unlessN ["user", "banned"] [Natsuzora.Node.var ["user", "name"] (Natsuzora.Modifier.none)]]

/-- unless with surrounding text -/
example : render "before{[#unless x]}inside{[/unless]}after" (.obj [("x", .bool false)]) [] = .ok "beforeinsideafter" := by
  render_stage [Natsuzora.Node.text "before", Natsuzora.Node.unlessN ["x"] [Natsuzora.Node.text "inside"], Natsuzora.Node.text "after"]

/-- unless true with surrounding text -/
example : render "before{[#unless x]}inside{[/unless]}after" (.obj [("x", .bool true)]) [] = .ok "beforeafter" := by
  render_stage [Natsuzora.Node.text "before", Natsuzora.Node.unlessN ["x"] [Natsuzora.Node.text "inside"], Natsuzora.Node.text "after"]

/-- nested unless blocks -/
example : render "{[#unless a]}{[#unless b]}both false{[/unless]}{[/unless]}" (.obj [("a", .bool false), ("b", .bool false)]) [] = .ok "both false" := by
  render_stage [Natsuzora.Node.unlessN ["a"] [Natsuzora.Node.unlessN ["b"] [Natsuzora.Node.text "both false"]]]

/-- nested unless outer true -/
example : render "{[#unless a]}{[#unless b]}inner{[/unless]}{[/unless]}" (.obj [("a", .bool true), ("b", .bool false)]) [] = .ok "" := by
  render_stage [Natsuzora.Node.unlessN ["a"] [Natsuzora.Node.unlessN ["b"] [Natsuzora.Node.text "inner"]]]

/-- unless with if inside -/
example : render "{[#unless hidden]}{[#if important]}!{[/if]}{[ msg ]}{[/unless]}" (.obj [("hidden", .bool false), ("important", .bool true), ("msg", .str "alert")]) [] = .ok "!alert" := by
  render_stage [Natsuzora.Node.unlessN ["hidden"] [Natsuzora.Node.ifN ["important"] [Natsuzora.Node.text "!"] none, Natsuzora.Node.var ["msg"] (Natsuzora.Modifier.none)]]

/-- unless inside each -/
example : render "{[#each items as item]}{[#unless item.done]}{[ item.name ]}{[/unless]}{[/each]}" (.obj [("items", .arr [.obj [("name", .str "a"), ("done", .bool false)], .obj [("name", .str "b"), ("done", .bool true)], .obj [("name", .str "c"), ("done", .bool false)]])]) [] = .ok "ac" := by
  render_stage [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.unlessN ["item", "done"] [Natsuzora.Node.var ["item", "name"] (Natsuzora.Modifier.none)]]]

/-- unless with empty body -/
example : render "a{[#unless x]}{[/unless]}b" (.obj [("x", .bool false)]) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.unlessN ["x"] [], Natsuzora.Node.text "b"]

end Natsuzora
