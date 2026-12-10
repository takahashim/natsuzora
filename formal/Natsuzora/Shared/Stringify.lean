import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `tests/stringify.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- stringify string -/
example : render "[{[ value ]}]" (.obj [("value", .str "hello")]) [] = .ok "[hello]" := by
  render_stage [Natsuzora.Node.text "[", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none), Natsuzora.Node.text "]"]

/-- stringify empty string -/
example : render "[{[ value ]}]" (.obj [("value", .str "")]) [] = .ok "[]" := by
  render_stage [Natsuzora.Node.text "[", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none), Natsuzora.Node.text "]"]

/-- stringify positive integer -/
example : render "[{[ value ]}]" (.obj [("value", .int (42))]) [] = .ok "[42]" := by
  render_stage [Natsuzora.Node.text "[", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none), Natsuzora.Node.text "]"]

/-- stringify negative integer -/
example : render "[{[ value ]}]" (.obj [("value", .int (-42))]) [] = .ok "[-42]" := by
  render_stage [Natsuzora.Node.text "[", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none), Natsuzora.Node.text "]"]

/-- stringify zero -/
example : render "[{[ value ]}]" (.obj [("value", .int (0))]) [] = .ok "[0]" := by
  render_stage [Natsuzora.Node.text "[", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none), Natsuzora.Node.text "]"]

/-- nullable modifier with null -/
example : render "[{[ value? ]}]" (.obj [("value", .null)]) [] = .ok "[]" := by
  render_stage [Natsuzora.Node.text "[", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.nullable), Natsuzora.Node.text "]"]

/-- nullable modifier with empty string -/
example : render "[{[ value? ]}]" (.obj [("value", .str "")]) [] = .ok "[]" := by
  render_stage [Natsuzora.Node.text "[", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.nullable), Natsuzora.Node.text "]"]

/-- nullable modifier with value -/
example : render "[{[ value? ]}]" (.obj [("value", .str "hello")]) [] = .ok "[hello]" := by
  render_stage [Natsuzora.Node.text "[", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.nullable), Natsuzora.Node.text "]"]

/-- required modifier with value -/
example : render "[{[ value! ]}]" (.obj [("value", .str "hello")]) [] = .ok "[hello]" := by
  render_stage [Natsuzora.Node.text "[", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.required), Natsuzora.Node.text "]"]

/-- required modifier with zero -/
example : render "[{[ value! ]}]" (.obj [("value", .int (0))]) [] = .ok "[0]" := by
  render_stage [Natsuzora.Node.text "[", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.required), Natsuzora.Node.text "]"]

/-- nullable modifier on nested path -/
example : render "[{[ user.name? ]}]" (.obj [("user", .obj [("name", .null)])]) [] = .ok "[]" := by
  render_stage [Natsuzora.Node.text "[", Natsuzora.Node.var ["user", "name"] (Natsuzora.Modifier.nullable), Natsuzora.Node.text "]"]

/-- required modifier on nested path -/
example : render "[{[ user.name! ]}]" (.obj [("user", .obj [("name", .str "Alice")])]) [] = .ok "[Alice]" := by
  render_stage [Natsuzora.Node.text "[", Natsuzora.Node.var ["user", "name"] (Natsuzora.Modifier.required), Natsuzora.Node.text "]"]

/-- stringify max safe integer -/
example : render "[{[ value ]}]" (.obj [("value", .int (9007199254740991))]) [] = .ok "[9007199254740991]" := by
  render_stage [Natsuzora.Node.text "[", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none), Natsuzora.Node.text "]"]

/-- stringify min safe integer -/
example : render "[{[ value ]}]" (.obj [("value", .int (-9007199254740991))]) [] = .ok "[-9007199254740991]" := by
  render_stage [Natsuzora.Node.text "[", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none), Natsuzora.Node.text "]"]

/-- stringify string with special chars (escaped) -/
example : render "[{[ value ]}]" (.obj [("value", .str "<>&\"'")]) [] = .ok "[&lt;&gt;&amp;&quot;&#39;]" := by
  render_stage [Natsuzora.Node.text "[", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none), Natsuzora.Node.text "]"]

/-- stringify unicode string -/
example : render "[{[ value ]}]" (.obj [("value", .str "こんにちは")]) [] = .ok "[こんにちは]" := by
  render_stage [Natsuzora.Node.text "[", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none), Natsuzora.Node.text "]"]

/-- stringify emoji -/
example : render "[{[ value ]}]" (.obj [("value", .str "Hello 👋")]) [] = .ok "[Hello 👋]" := by
  render_stage [Natsuzora.Node.text "[", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none), Natsuzora.Node.text "]"]

end Natsuzora
