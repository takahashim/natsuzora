import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `tests/if_block.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- if true shows content -/
example : render "{[#if visible]}Hello{[/if]}" (.obj [("visible", .bool true)]) [] = .ok "Hello" := by
  render_stage [Natsuzora.Node.ifN ["visible"] [Natsuzora.Node.text "Hello"] none]

/-- if false hides content -/
example : render "{[#if visible]}Hello{[/if]}" (.obj [("visible", .bool false)]) [] = .ok "" := by
  render_stage [Natsuzora.Node.ifN ["visible"] [Natsuzora.Node.text "Hello"] none]

/-- if else - true branch -/
example : render "{[#if visible]}Yes{[#else]}No{[/if]}" (.obj [("visible", .bool true)]) [] = .ok "Yes" := by
  render_stage [Natsuzora.Node.ifN ["visible"] [Natsuzora.Node.text "Yes"] (some [Natsuzora.Node.text "No"])]

/-- if else - false branch -/
example : render "{[#if visible]}Yes{[#else]}No{[/if]}" (.obj [("visible", .bool false)]) [] = .ok "No" := by
  render_stage [Natsuzora.Node.ifN ["visible"] [Natsuzora.Node.text "Yes"] (some [Natsuzora.Node.text "No"])]

/-- nested if blocks -/
example : render "{[#if a]}{[#if b]}both{[/if]}{[/if]}" (.obj [("a", .bool true), ("b", .bool true)]) [] = .ok "both" := by
  render_stage [Natsuzora.Node.ifN ["a"] [Natsuzora.Node.ifN ["b"] [Natsuzora.Node.text "both"] none] none]

/-- if with path condition -/
example : render "{[#if user.active]}Active{[/if]}" (.obj [("user", .obj [("active", .bool true)])]) [] = .ok "Active" := by
  render_stage [Natsuzora.Node.ifN ["user", "active"] [Natsuzora.Node.text "Active"] none]

/-- if with variable in body -/
example : render "{[#if show]}{[ message ]}{[/if]}" (.obj [("show", .bool true), ("message", .str "Hello")]) [] = .ok "Hello" := by
  render_stage [Natsuzora.Node.ifN ["show"] [Natsuzora.Node.var ["message"] (Natsuzora.Modifier.none)] none]

/-- if else with variables -/
example : render "{[#if show]}{[ yes ]}{[#else]}{[ no ]}{[/if]}" (.obj [("show", .bool false), ("yes", .str "YES"), ("no", .str "NO")]) [] = .ok "NO" := by
  render_stage [Natsuzora.Node.ifN ["show"] [Natsuzora.Node.var ["yes"] (Natsuzora.Modifier.none)] (some [Natsuzora.Node.var ["no"] (Natsuzora.Modifier.none)])]

/-- if with surrounding text -/
example : render "Before{[#if show]}Inside{[/if]}After" (.obj [("show", .bool true)]) [] = .ok "BeforeInsideAfter" := by
  render_stage [Natsuzora.Node.text "Before", Natsuzora.Node.ifN ["show"] [Natsuzora.Node.text "Inside"] none, Natsuzora.Node.text "After"]

/-- if false with surrounding text -/
example : render "Before{[#if show]}Inside{[/if]}After" (.obj [("show", .bool false)]) [] = .ok "BeforeAfter" := by
  render_stage [Natsuzora.Node.text "Before", Natsuzora.Node.ifN ["show"] [Natsuzora.Node.text "Inside"] none, Natsuzora.Node.text "After"]

/-- multiple if blocks -/
example : render "{[#if a]}A{[/if]}{[#if b]}B{[/if]}" (.obj [("a", .bool true), ("b", .bool true)]) [] = .ok "AB" := by
  render_stage [Natsuzora.Node.ifN ["a"] [Natsuzora.Node.text "A"] none, Natsuzora.Node.ifN ["b"] [Natsuzora.Node.text "B"] none]

/-- if truthy non-empty string -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .str "hello")]) [] = .ok "yes" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- if truthy non-zero integer -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .int (1))]) [] = .ok "yes" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- if truthy negative integer -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .int (-1))]) [] = .ok "yes" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- if truthy non-empty array -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .arr [.int (1)])]) [] = .ok "yes" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- if truthy non-empty object -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .obj [("a", .int (1))])]) [] = .ok "yes" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

end Natsuzora
