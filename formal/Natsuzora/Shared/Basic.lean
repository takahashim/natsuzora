import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `tests/basic.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- plain text -/
example : render "Hello, world!" (.obj []) [] = .ok "Hello, world!" := by
  render_stage [Natsuzora.Node.text "Hello, world!"]

/-- simple string variable -/
example : render "Hello, {[ name ]}!" (.obj [("name", .str "Alice")]) [] = .ok "Hello, Alice!" := by
  render_stage [Natsuzora.Node.text "Hello, ", Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none), Natsuzora.Node.text "!"]

/-- integer variable -/
example : render "Count: {[ count ]}" (.obj [("count", .int (42))]) [] = .ok "Count: 42" := by
  render_stage [Natsuzora.Node.text "Count: ", Natsuzora.Node.var ["count"] (Natsuzora.Modifier.none)]

/-- negative integer -/
example : render "Value: {[ value ]}" (.obj [("value", .int (-123))]) [] = .ok "Value: -123" := by
  render_stage [Natsuzora.Node.text "Value: ", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none)]

/-- zero integer -/
example : render "Value: {[ value ]}" (.obj [("value", .int (0))]) [] = .ok "Value: 0" := by
  render_stage [Natsuzora.Node.text "Value: ", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none)]

/-- dotted path -/
example : render "{[ user.name ]}" (.obj [("user", .obj [("name", .str "Bob")])]) [] = .ok "Bob" := by
  render_stage [Natsuzora.Node.var ["user", "name"] (Natsuzora.Modifier.none)]

/-- deep nested path -/
example : render "{[ a.b.c.d ]}" (.obj [("a", .obj [("b", .obj [("c", .obj [("d", .str "deep")])])])]) [] = .ok "deep" := by
  render_stage [Natsuzora.Node.var ["a", "b", "c", "d"] (Natsuzora.Modifier.none)]

/-- multiple variables -/
example : render "{[ first ]} {[ last ]}" (.obj [("first", .str "John"), ("last", .str "Doe")]) [] = .ok "John Doe" := by
  render_stage [Natsuzora.Node.var ["first"] (Natsuzora.Modifier.none), Natsuzora.Node.text " ", Natsuzora.Node.var ["last"] (Natsuzora.Modifier.none)]

/-- variable with surrounding text -/
example : render "Hello, {[ name ]}! Welcome." (.obj [("name", .str "World")]) [] = .ok "Hello, World! Welcome." := by
  render_stage [Natsuzora.Node.text "Hello, ", Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none), Natsuzora.Node.text "! Welcome."]

/-- html escaping ampersand -/
example : render "{[ value ]}" (.obj [("value", .str "a & b")]) [] = .ok "a &amp; b" := by
  render_stage [Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none)]

/-- html escaping less than -/
example : render "{[ value ]}" (.obj [("value", .str "a < b")]) [] = .ok "a &lt; b" := by
  render_stage [Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none)]

/-- html escaping greater than -/
example : render "{[ value ]}" (.obj [("value", .str "a > b")]) [] = .ok "a &gt; b" := by
  render_stage [Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none)]

/-- html escaping double quote -/
example : render "{[ value ]}" (.obj [("value", .str "a \"b\" c")]) [] = .ok "a &quot;b&quot; c" := by
  render_stage [Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none)]

/-- html escaping single quote -/
example : render "{[ value ]}" (.obj [("value", .str "a 'b' c")]) [] = .ok "a &#39;b&#39; c" := by
  render_stage [Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none)]

/-- html escaping script tag -/
example : render "{[ html ]}" (.obj [("html", .str "<script>alert('xss')</script>")]) [] = .ok "&lt;script&gt;alert(&#39;xss&#39;)&lt;/script&gt;" := by
  render_stage [Natsuzora.Node.var ["html"] (Natsuzora.Modifier.none)]

/-- whitespace in tag -/
example : render "{[  name  ]}" (.obj [("name", .str "test")]) [] = .ok "test" := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none)]

/-- no whitespace in tag -/
example : render "{[name]}" (.obj [("name", .str "test")]) [] = .ok "test" := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none)]

/-- whole number float treated as integer -/
example : render "Value: {[ value ]}" (.obj [("value", .int (42))]) [] = .ok "Value: 42" := by
  render_stage [Natsuzora.Node.text "Value: ", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none)]

/-- negative whole number float treated as integer -/
example : render "Value: {[ value ]}" (.obj [("value", .int (-123))]) [] = .ok "Value: -123" := by
  render_stage [Natsuzora.Node.text "Value: ", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none)]

/-- zero float treated as integer -/
example : render "Value: {[ value ]}" (.obj [("value", .int (0))]) [] = .ok "Value: 0" := by
  render_stage [Natsuzora.Node.text "Value: ", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none)]

/-- non-ASCII (Japanese) text body -/
example : render "こんにちは、世界!" (.obj []) [] = .ok "こんにちは、世界!" := by
  render_stage [Natsuzora.Node.text "こんにちは、世界!"]

/-- non-ASCII (Japanese) variable interpolation -/
example : render "こんにちは、{[ name ]}さん!" (.obj [("name", .str "太郎")]) [] = .ok "こんにちは、太郎さん!" := by
  render_stage [Natsuzora.Node.text "こんにちは、", Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none), Natsuzora.Node.text "さん!"]

/-- non-ASCII text with escape and tag -/
example : render "青空文庫 {[{]} {[ title ]} 公開" (.obj [("title", .str "羅生門")]) [] = .ok "青空文庫 {[ 羅生門 公開" := by
  render_stage [Natsuzora.Node.text "青空文庫 {[ ", Natsuzora.Node.var ["title"] (Natsuzora.Modifier.none), Natsuzora.Node.text " 公開"]

/-- mixed ASCII and Japanese around tag -/
example : render "Hello, {[ name ]}さん! Today is 今日." (.obj [("name", .str "Alice")]) [] = .ok "Hello, Aliceさん! Today is 今日." := by
  render_stage [Natsuzora.Node.text "Hello, ", Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none), Natsuzora.Node.text "さん! Today is 今日."]

/-- emoji (4-byte UTF-8) in text body -/
example : render "🌸春が来た🌸" (.obj []) [] = .ok "🌸春が来た🌸" := by
  render_stage [Natsuzora.Node.text "🌸春が来た🌸"]

/-- Japanese variable value in ASCII template -/
example : render "Title: {[ title ]}" (.obj [("title", .str "吾輩は猫である")]) [] = .ok "Title: 吾輩は猫である" := by
  render_stage [Natsuzora.Node.text "Title: ", Natsuzora.Node.var ["title"] (Natsuzora.Modifier.none)]

end Natsuzora
