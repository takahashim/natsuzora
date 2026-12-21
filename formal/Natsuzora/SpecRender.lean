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

/-- §4.7 textarea -/
example : render "<textarea>{[ x ]}</textarea>" (.obj [("x", .str "</textarea>")]) [] = .ok "<textarea>&lt;/textarea&gt;</textarea>" := by
  render_stage [Natsuzora.Node.text "<textarea>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</textarea>"]

/-- §4.7 event handler -/
example : render "<a onclick=\"{[ x ]}\">" (.obj [("x", .str "f()")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a onclick=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 unquoted attribute -/
example : render "<a title={[ x ]}>" (.obj [("x", .str "t")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a title=", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text ">"]

/-- §4.7 script element -/
example : render "<script>{[ x ]}</script>" (.obj [("x", .str "1")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<script>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</script>"]

/-- §4.7 html comment -/
example : render "<!-- {[ x ]} -->" (.obj [("x", .str "1")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<!-- ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text " -->"]

/-- §4.7 script src -/
example : render "<script src=\"{[ x ]}\"></script>" (.obj [("x", .str "/a.js")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<script src=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\"></script>"]

/-- §4.7 javascript url -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str " JavaScript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 data url -/
example : render "<img src=\"{[ x ]}\">" (.obj [("x", .str "data:text/html,x")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<img src=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 https url -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "https://example.com/")]) [] = .ok "<a href=\"https://example.com/\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 relative url with a colon -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "a/b:c")]) [] = .ok "<a href=\"a/b:c\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 relative url -/
example : render "<a href=\"/u/{[ x ]}\">" (.obj [("x", .str "javascript:alert(1)")]) [] = .ok "<a href=\"/u/javascript:alert(1)\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"/u/", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 prefix in the template -/
example : render "<a href=\"ja{[ x ]}\">" (.obj [("x", .str "vascript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"ja", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 scheme after the data -/
example : render "<a href=\"{[ x ]}script:alert(1)\">" (.obj [("x", .str "java")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "script:alert(1)\">"]

/-- §4.7 character reference before the data -/
example : render "<a href=\"&#x6A;ava{[ x ]}\">" (.obj [("x", .str "script:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"&#x6A;ava", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 optional attribute -/
example : render "<a {[#if a]}class=\"c\"{[/if]} title=\"{[ x ]}\">" (.obj [("a", .bool false), ("x", .str "t")]) [] = .ok "<a  title=\"t\">" := by
  render_stage [Natsuzora.Node.text "<a ", Natsuzora.Node.ifN ["a"] [Natsuzora.Node.text "class=\"c\""] none, Natsuzora.Node.text " title=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 branches in different places -/
example : render "<a {[#if a]}title=\"{[#else]}href=\"{[/if]}{[ x ]}\">" (.obj [("a", .bool true), ("x", .str "t")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a ", Natsuzora.Node.ifN ["a"] [Natsuzora.Node.text "title=\""] (some [Natsuzora.Node.text "href=\""]), Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 each body not run -/
example : render "{[#each xs as x]}{[ x ]}<a {[/each]}" (.obj [("xs", .arr [])]) [] = .error .context := by
  render_stage [Natsuzora.Node.eachN ["xs"] "x" [Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "<a "]]

/-- §4.7 each in a url -/
example : render "<a href=\"{[#each xs as x]}{[ x ]}{[/each]}\">" (.obj [("xs", .arr [.str "a", .str "b:c"])]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.eachN ["xs"] "x" [Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)], Natsuzora.Node.text "\">"]

/-- §4.7 style value -/
example : render "<div style=\"color: {[ x ]};\">" (.obj [("x", .str "#aabbcc")]) [] = .ok "<div style=\"color: #aabbcc;\">" := by
  render_stage [Natsuzora.Node.text "<div style=\"color: ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text ";\">"]

/-- §4.7 style declaration -/
example : render "<div style=\"color: {[ x ]}\">" (.obj [("x", .str "red; position: fixed")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<div style=\"color: ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 style function -/
example : render "<div style=\"background: {[ x ]}\">" (.obj [("x", .str "url(https://example.com/)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<div style=\"background: ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 data attribute for a script -/
example : render "<button data-id=\"{[ x ]}\">" (.obj [("x", .str "a\"b")]) [] = .ok "<button data-id=\"a&quot;b\">" := by
  render_stage [Natsuzora.Node.text "<button data-id=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 data attribute as url -/
example : render "<a data-href=\"{[ x ]}\">" (.obj [("x", .str "javascript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a data-href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 custom url attribute -/
example : render "<a data-image-url=\"{[ x ]}\">" (.obj [("x", .str "javascript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a data-image-url=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 xlink href -/
example : render "<svg><a xlink:href=\"{[ x ]}\">" (.obj [("x", .str "javascript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<svg><a xlink:href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- §4.7 unsecure in an attribute -/
example : render "<a title=\"{[!unsecure x ]}\">" (.obj [("x", .str "t")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a title=\"", Natsuzora.Node.unsecure ["x"], Natsuzora.Node.text "\">"]

/-- §4.7 noscript content -/
example : render "<noscript>{[ x ]}</noscript>" (.obj [("x", .str "<b>")]) [] = .ok "<noscript>&lt;b&gt;</noscript>" := by
  render_stage [Natsuzora.Node.text "<noscript>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</noscript>"]

/-- §4.7 unquoted attribute in noscript -/
example : render "<noscript><img src={[ x ]}></noscript>" (.obj [("x", .str "a")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<noscript><img src=", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "></noscript>"]

/-- §4.7 javascript url in noscript -/
example : render "<noscript><iframe src=\"{[ x ]}\"></iframe></noscript>" (.obj [("x", .str "javascript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<noscript><iframe src=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\"></iframe></noscript>"]

end Natsuzora
