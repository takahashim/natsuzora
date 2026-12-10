import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `tests/truthiness.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- false is falsy -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .bool false)]) [] = .ok "no" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- true is truthy -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .bool true)]) [] = .ok "yes" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- null is falsy -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .null)]) [] = .ok "no" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- zero is falsy -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .int (0))]) [] = .ok "no" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- positive integer is truthy -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .int (1))]) [] = .ok "yes" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- negative integer is truthy -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .int (-1))]) [] = .ok "yes" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- large integer is truthy -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .int (9007199254740991))]) [] = .ok "yes" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- empty string is falsy -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .str "")]) [] = .ok "no" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- non-empty string is truthy -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .str "hello")]) [] = .ok "yes" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- whitespace string is truthy -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .str " ")]) [] = .ok "yes" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- empty array is falsy -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .arr [])]) [] = .ok "no" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- non-empty array is truthy -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .arr [.int (1), .int (2), .int (3)])]) [] = .ok "yes" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- array with null is truthy -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .arr [.null])]) [] = .ok "yes" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- empty object is falsy -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .obj [])]) [] = .ok "no" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

/-- non-empty object is truthy -/
example : render "{[#if value]}yes{[#else]}no{[/if]}" (.obj [("value", .obj [("key", .str "value")])]) [] = .ok "yes" := by
  render_stage [Natsuzora.Node.ifN ["value"] [Natsuzora.Node.text "yes"] (some [Natsuzora.Node.text "no"])]

end Natsuzora
