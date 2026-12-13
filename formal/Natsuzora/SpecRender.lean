import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `spec_examples.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- §3.3 truthiness of false -/
example : render "{[#if v]}T{[#else]}F{[/if]}" (.obj [("v", .bool false)]) [] = .ok "F" := by
  render_stage [Natsuzora.Node.ifN ["v"] [Natsuzora.Node.text "T"] (some [Natsuzora.Node.text "F"])]

/-- §3.3 truthiness of null -/
example : render "{[#if v]}T{[#else]}F{[/if]}" (.obj [("v", .null)]) [] = .ok "F" := by
  render_stage [Natsuzora.Node.ifN ["v"] [Natsuzora.Node.text "T"] (some [Natsuzora.Node.text "F"])]

/-- §3.3 truthiness of 0 -/
example : render "{[#if v]}T{[#else]}F{[/if]}" (.obj [("v", .int (0))]) [] = .ok "F" := by
  render_stage [Natsuzora.Node.ifN ["v"] [Natsuzora.Node.text "T"] (some [Natsuzora.Node.text "F"])]

/-- §3.3 truthiness of "" -/
example : render "{[#if v]}T{[#else]}F{[/if]}" (.obj [("v", .str "")]) [] = .ok "F" := by
  render_stage [Natsuzora.Node.ifN ["v"] [Natsuzora.Node.text "T"] (some [Natsuzora.Node.text "F"])]

/-- §3.3 truthiness of [] -/
example : render "{[#if v]}T{[#else]}F{[/if]}" (.obj [("v", .arr [])]) [] = .ok "F" := by
  render_stage [Natsuzora.Node.ifN ["v"] [Natsuzora.Node.text "T"] (some [Natsuzora.Node.text "F"])]

/-- §3.3 truthiness of {} -/
example : render "{[#if v]}T{[#else]}F{[/if]}" (.obj [("v", .obj [])]) [] = .ok "F" := by
  render_stage [Natsuzora.Node.ifN ["v"] [Natsuzora.Node.text "T"] (some [Natsuzora.Node.text "F"])]

/-- §3.3 truthiness of "0" -/
example : render "{[#if v]}T{[#else]}F{[/if]}" (.obj [("v", .str "0")]) [] = .ok "T" := by
  render_stage [Natsuzora.Node.ifN ["v"] [Natsuzora.Node.text "T"] (some [Natsuzora.Node.text "F"])]

/-- §3.3 truthiness of true -/
example : render "{[#if v]}T{[#else]}F{[/if]}" (.obj [("v", .bool true)]) [] = .ok "T" := by
  render_stage [Natsuzora.Node.ifN ["v"] [Natsuzora.Node.text "T"] (some [Natsuzora.Node.text "F"])]

/-- §3.3 truthiness of 1 -/
example : render "{[#if v]}T{[#else]}F{[/if]}" (.obj [("v", .int (1))]) [] = .ok "T" := by
  render_stage [Natsuzora.Node.ifN ["v"] [Natsuzora.Node.text "T"] (some [Natsuzora.Node.text "F"])]

/-- §3.3 truthiness of "a" -/
example : render "{[#if v]}T{[#else]}F{[/if]}" (.obj [("v", .str "a")]) [] = .ok "T" := by
  render_stage [Natsuzora.Node.ifN ["v"] [Natsuzora.Node.text "T"] (some [Natsuzora.Node.text "F"])]

/-- §3.3 truthiness of [1] -/
example : render "{[#if v]}T{[#else]}F{[/if]}" (.obj [("v", .arr [.int (1)])]) [] = .ok "T" := by
  render_stage [Natsuzora.Node.ifN ["v"] [Natsuzora.Node.text "T"] (some [Natsuzora.Node.text "F"])]

/-- §3.3 truthiness of {"a":1} -/
example : render "{[#if v]}T{[#else]}F{[/if]}" (.obj [("v", .obj [("a", .int (1))])]) [] = .ok "T" := by
  render_stage [Natsuzora.Node.ifN ["v"] [Natsuzora.Node.text "T"] (some [Natsuzora.Node.text "F"])]

/-- §3.4 stringify "abc" -/
example : render "{[ v ]}" (.obj [("v", .str "abc")]) [] = .ok "abc" := by
  render_stage [Natsuzora.Node.var ["v"] (Natsuzora.Modifier.none)]

/-- §3.4 stringify 123 -/
example : render "{[ v ]}" (.obj [("v", .int (123))]) [] = .ok "123" := by
  render_stage [Natsuzora.Node.var ["v"] (Natsuzora.Modifier.none)]

/-- §3.4 stringify -45 -/
example : render "{[ v ]}" (.obj [("v", .int (-45))]) [] = .ok "-45" := by
  render_stage [Natsuzora.Node.var ["v"] (Natsuzora.Modifier.none)]

/-- §3.4 stringify null -/
example : render "{[ v ]}" (.obj [("v", .null)]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["v"] (Natsuzora.Modifier.none)]

/-- §3.4 stringify true -/
example : render "{[ v ]}" (.obj [("v", .bool true)]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["v"] (Natsuzora.Modifier.none)]

/-- §3.4 stringify false -/
example : render "{[ v ]}" (.obj [("v", .bool false)]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["v"] (Natsuzora.Modifier.none)]

/-- §3.4 stringify [] -/
example : render "{[ v ]}" (.obj [("v", .arr [])]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["v"] (Natsuzora.Modifier.none)]

/-- §3.4 stringify {} -/
example : render "{[ v ]}" (.obj [("v", .obj [])]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["v"] (Natsuzora.Modifier.none)]

/-- §4.3.1 left trim example -/
example : render "line1\n  {[- x ]}" (.obj [("x", .str "")]) [] = .ok "line1\n" := by
  render_stage [Natsuzora.Node.text "line1\n", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)]

/-- §4.3.2 right trim example -/
example : render "{[ x -]}  \nafter" (.obj [("x", .str "")]) [] = .ok "after" := by
  render_stage [Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "after"]

/-- §4.4 modifier none on undefined -/
example : render "{[ name ]}" (.obj []) [] = .error .undefinedVariable := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none)]

/-- §4.4 modifier ? on undefined -/
example : render "{[ name? ]}" (.obj []) [] = .error .undefinedVariable := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.nullable)]

/-- §4.4 modifier ! on undefined -/
example : render "{[ name! ]}" (.obj []) [] = .error .undefinedVariable := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.required)]

/-- §4.4 modifier none on null -/
example : render "{[ name ]}" (.obj [("name", .null)]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none)]

/-- §4.4 modifier ? on null -/
example : render "{[ name? ]}" (.obj [("name", .null)]) [] = .ok "" := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.nullable)]

/-- §4.4 modifier ! on null -/
example : render "{[ name! ]}" (.obj [("name", .null)]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.required)]

/-- §4.4 modifier none on empty -/
example : render "{[ name ]}" (.obj [("name", .str "")]) [] = .ok "" := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none)]

/-- §4.4 modifier ? on empty -/
example : render "{[ name? ]}" (.obj [("name", .str "")]) [] = .ok "" := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.nullable)]

/-- §4.4 modifier ! on empty -/
example : render "{[ name! ]}" (.obj [("name", .str "")]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.required)]

/-- §4.4 modifier none on value -/
example : render "{[ name ]}" (.obj [("name", .str "x")]) [] = .ok "x" := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none)]

/-- §4.4 modifier ? on value -/
example : render "{[ name? ]}" (.obj [("name", .str "x")]) [] = .ok "x" := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.nullable)]

/-- §4.4 modifier ! on value -/
example : render "{[ name! ]}" (.obj [("name", .str "x")]) [] = .ok "x" := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.required)]

/-- §4.7 text -/
example : render "<p>{[ x ]}</p>" (.obj [("x", .str "<b>")]) [] = .ok "<p>&lt;b&gt;</p>" := by
  render_stage [Natsuzora.Node.text "<p>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</p>"]

/-- §4.7 quoted attribute -/
example : render "<a title=\"{[ x ]}\">" (.obj [("x", .str "a\"b")]) [] = .ok "<a title=\"a&quot;b\">" := by
  render_stage [Natsuzora.Node.text "<a title=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 event handler -/
example : render "<a onclick=\"{[ x ]}\">" (.obj [("x", .str "f()")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a onclick=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 unquoted attribute -/
example : render "<a title={[ x ]}>" (.obj [("x", .str "t")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a title=", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text ">"]

/-- §4.7 javascript url -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str " JavaScript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 relative url -/
example : render "<a href=\"/u/{[ x ]}\">" (.obj [("x", .str "javascript:alert(1)")]) [] = .ok "<a href=\"/u/javascript:alert(1)\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"/u/", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 script element -/
example : render "<script>{[ x ]}</script><b title=\"{[ x ]}\">" (.obj [("x", .str "1")]) [] = .ok "<script>1</script><b title=\"1\">" := by
  render_stage [Natsuzora.Node.text "<script>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</script><b title=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

end Natsuzora
