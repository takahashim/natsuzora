import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `tests/context.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- text content -/
example : render "<p>{[ x ]}</p>" (.obj [("x", .str "<b>")]) [] = .ok "<p>&lt;b&gt;</p>" := by
  render_stage [Natsuzora.Node.text "<p>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</p>"]

/-- double-quoted attribute -/
example : render "<a title=\"{[ x ]}\">" (.obj [("x", .str "a\"b")]) [] = .ok "<a title=\"a&quot;b\">" := by
  render_stage [Natsuzora.Node.text "<a title=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- single-quoted attribute -/
example : render "<a title='{[ x ]}'>" (.obj [("x", .str "a'b")]) [] = .ok "<a title='a&#39;b'>" := by
  render_stage [Natsuzora.Node.text "<a title='", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "'>"]

/-- attribute after other attributes -/
example : render "<input type=\"text\" disabled value=\"{[ x ]}\">" (.obj [("x", .str "v")]) [] = .ok "<input type=\"text\" disabled value=\"v\">" := by
  render_stage [Natsuzora.Node.text "<input type=\"text\" disabled value=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- several interpolations in one value -/
example : render "<a class=\"{[ a ]} {[ b ]}\">" (.obj [("a", .str "x"), ("b", .str "y")]) [] = .ok "<a class=\"x y\">" := by
  render_stage [Natsuzora.Node.text "<a class=\"", Natsuzora.Node.var ["a"] (Natsuzora.Modifier.none), Natsuzora.Node.text " ", Natsuzora.Node.var ["b"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- after the tag ends -/
example : render "<a href=\"/\">{[ x ]}</a>" (.obj [("x", .str "t")]) [] = .ok "<a href=\"/\">t</a>" := by
  render_stage [Natsuzora.Node.text "<a href=\"/\">", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</a>"]

/-- comment -/
example : render "<!-- {[ x ]} -->" (.obj [("x", .str "c")]) [] = .ok "<!-- c -->" := by
  render_stage [Natsuzora.Node.text "<!-- ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text " -->"]

/-- doctype then text -/
example : render "<!DOCTYPE html><p>{[ x ]}</p>" (.obj [("x", .str "t")]) [] = .ok "<!DOCTYPE html><p>t</p>" := by
  render_stage [Natsuzora.Node.text "<!DOCTYPE html><p>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</p>"]

/-- script element content -/
example : render "<script>var n = {[ n ]};</script>" (.obj [("n", .int (1))]) [] = .ok "<script>var n = 1;</script>" := by
  render_stage [Natsuzora.Node.text "<script>var n = ", Natsuzora.Node.var ["n"] (Natsuzora.Modifier.none), Natsuzora.Node.text ";</script>"]

/-- less-than inside script is not a tag -/
example : render "<script>if (a<b) { f() }</script><p>{[ x ]}</p><script>a<b</script>{[ x ]}" (.obj [("x", .str "t")]) [] = .ok "<script>if (a<b) { f() }</script><p>t</p><script>a<b</script>t" := by
  render_stage [Natsuzora.Node.text "<script>if (a<b) { f() }</script><p>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</p><script>a<b</script>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)]

/-- textarea content -/
example : render "<textarea>{[ x ]}</textarea>" (.obj [("x", .str "</textarea>")]) [] = .ok "<textarea>&lt;/textarea&gt;</textarea>" := by
  render_stage [Natsuzora.Node.text "<textarea>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</textarea>"]

/-- raw text end tag is case-insensitive -/
example : render "<STYLE>p{}</Style>{[ x ]}" (.obj [("x", .str "t")]) [] = .ok "<STYLE>p{}</Style>t" := by
  render_stage [Natsuzora.Node.text "<STYLE>p{}</Style>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)]

/-- less-than then space is text -/
example : render "a < {[ x ]}" (.obj [("x", .str "b")]) [] = .ok "a < b" := by
  render_stage [Natsuzora.Node.text "a < ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)]

/-- relative url -/
example : render "<a href=\"/users/{[ id ]}\">" (.obj [("id", .str "javascript:alert(1)")]) [] = .ok "<a href=\"/users/javascript:alert(1)\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"/users/", Natsuzora.Node.var ["id"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- https url from data -/
example : render "<a href=\"{[ url ]}\">" (.obj [("url", .str "https://example.com/")]) [] = .ok "<a href=\"https://example.com/\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["url"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- url with scheme in template -/
example : render "<a href=\"https://{[ host ]}/\">" (.obj [("host", .str "javascript:x")]) [] = .ok "<a href=\"https://javascript:x/\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"https://", Natsuzora.Node.var ["host"] (Natsuzora.Modifier.none), Natsuzora.Node.text "/\">"]

/-- static javascript url is not checked -/
example : render "<a href=\"javascript:{[ x ]}\">" (.obj [("x", .str "void(0)")]) [] = .ok "<a href=\"javascript:void(0)\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"javascript:", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- javascript in a non-url attribute -/
example : render "<a title=\"{[ x ]}\">" (.obj [("x", .str "javascript:alert(1)")]) [] = .ok "<a title=\"javascript:alert(1)\">" := by
  render_stage [Natsuzora.Node.text "<a title=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- static event handler -/
example : render "<button onclick=\"go()\">{[ x ]}</button>" (.obj [("x", .str "t")]) [] = .ok "<button onclick=\"go()\">t</button>" := by
  render_stage [Natsuzora.Node.text "<button onclick=\"go()\">", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</button>"]

/-- unsecure is not checked -/
example : render "<a {[!unsecure attrs ]}>{[ x ]}</a>" (.obj [("attrs", .str "onclick=\"f()\""), ("x", .str "t")]) [] = .ok "<a onclick=\"f()\">t</a>" := by
  render_stage [Natsuzora.Node.text "<a ", Natsuzora.Node.unsecure ["attrs"], Natsuzora.Node.text ">", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</a>"]

/-- unsecure moves the context -/
example : render "{[!unsecure open ]}{[ x ]}\">" (.obj [("open", .str "<a title=\""), ("x", .str "t")]) [] = .ok "<a title=\"t\">" := by
  render_stage [Natsuzora.Node.unsecure ["open"], Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- partial continues the context of the caller -/
example : render "<a title=\"{[!include /t ]}\">" (.obj [("x", .str "t")]) [("/t", "{[ x ]}")] = .ok "<a title=\"t\">" := by
  render_stageP [Natsuzora.Node.text "<a title=\"", Natsuzora.Node.includeN "/t" [], Natsuzora.Node.text "\">"] [("/t", Except.ok [Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)])]

/-- context continues across each iterations -/
example : render "{[#each xs as x]}<b>{[ x ]}</b>{[/each]}" (.obj [("xs", .arr [.str "a", .str "b"])]) [] = .ok "<b>a</b><b>b</b>" := by
  render_stage [Natsuzora.Node.eachN ["xs"] "x" [Natsuzora.Node.text "<b>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</b>"]]

/-- nullable null in an attribute -/
example : render "<a title=\"{[ x? ]}\">" (.obj [("x", .null)]) [] = .ok "<a title=\"\">" := by
  render_stage [Natsuzora.Node.text "<a title=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.nullable), Natsuzora.Node.text "\">"]

/-- event handler attribute -/
example : render "<a onclick=\"{[ x ]}\">" (.obj [("x", .str "f()")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a onclick=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- event handler attribute in upper case -/
example : render "<a ONMouseOver=\"{[ x ]}\">" (.obj [("x", .str "f()")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a ONMouseOver=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- event handler with empty value -/
example : render "<a onclick=\"{[ x ]}\">" (.obj [("x", .str "")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a onclick=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- srcdoc attribute -/
example : render "<iframe srcdoc=\"{[ x ]}\"></iframe>" (.obj [("x", .str "<script>alert(1)</script>")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<iframe srcdoc=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\"></iframe>"]

/-- svg animation value -/
example : render "<svg><set attributeName=\"href\" to=\"{[ x ]}\"/></svg>" (.obj [("x", .str "javascript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<svg><set attributeName=\"href\" to=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\"/></svg>"]

/-- unquoted attribute value -/
example : render "<a title={[ x ]}>" (.obj [("x", .str "t")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a title=", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text ">"]

/-- attribute name position -/
example : render "<div {[ x ]}>" (.obj [("x", .str "onclick=alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<div ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text ">"]

/-- after attribute name -/
example : render "<input checked {[ x ]}>" (.obj [("x", .str "t")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<input checked ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text ">"]

/-- after a quoted value -/
example : render "<a title=\"t\"{[ x ]}>" (.obj [("x", .str "t")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a title=\"t\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text ">"]

/-- tag name -/
example : render "<{[ x ]}>" (.obj [("x", .str "script")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text ">"]

/-- end tag name -/
example : render "</{[ x ]}>" (.obj [("x", .str "p")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "</", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text ">"]

/-- element name continued -/
example : render "<h{[ n ]}>" (.obj [("n", .int (1))]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<h", Natsuzora.Node.var ["n"] (Natsuzora.Modifier.none), Natsuzora.Node.text ">"]

/-- after equals -/
example : render "<a title= {[ x ]}>" (.obj [("x", .str "t")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a title= ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text ">"]

/-- javascript url -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "javascript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- javascript url in upper case with leading space -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str " JavaScript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- javascript url with a tab inside -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "java\tscript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- vbscript url -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "vbscript:msgbox(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- data url -/
example : render "<iframe src=\"{[ x ]}\"></iframe>" (.obj [("x", .str "data:text/html,<script>alert(1)</script>")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<iframe src=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\"></iframe>"]

/-- javascript url split over two interpolations -/
example : render "<a href=\"{[ a ]}{[ b ]}\">" (.obj [("a", .str "java"), ("b", .str "script:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["a"] (Natsuzora.Modifier.none), Natsuzora.Node.var ["b"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- javascript url completed by data -/
example : render "<a href=\"java{[ b ]}\">" (.obj [("b", .str "script:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"java", Natsuzora.Node.var ["b"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- form action -/
example : render "<form action=\"{[ x ]}\">" (.obj [("x", .str "javascript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<form action=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- formaction -/
example : render "<button formaction=\"{[ x ]}\">" (.obj [("x", .str "javascript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<button formaction=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- xlink href -/
example : render "<svg><a xlink:href=\"{[ x ]}\"></a></svg>" (.obj [("x", .str "javascript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<svg><a xlink:href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\"></a></svg>"]

/-- context error inside a partial -/
example : render "<a onclick=\"{[!include /h ]}\">" (.obj [("x", .str "f()")]) [("/h", "{[ x ]}")] = .error .context := by
  render_stageP [Natsuzora.Node.text "<a onclick=\"", Natsuzora.Node.includeN "/h" [], Natsuzora.Node.text "\">"] [("/h", Except.ok [Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)])]

/-- context error inside an each body -/
example : render "<a {[#each xs as x]}{[ x ]}{[/each]}>" (.obj [("xs", .arr [.str "t"])]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a ", Natsuzora.Node.eachN ["xs"] "x" [Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)], Natsuzora.Node.text ">"]

/-- integer in an event handler -/
example : render "<a onclick=\"{[ n ]}\">" (.obj [("n", .int (1))]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a onclick=\"", Natsuzora.Node.var ["n"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- undefined variable is reported before the context -/
example : render "<a onclick=\"{[ x ]}\">" (.obj []) [] = .error .undefinedVariable := by
  render_stage [Natsuzora.Node.text "<a onclick=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- type error is reported before the context -/
example : render "<a onclick=\"{[ x ]}\">" (.obj [("x", .bool true)]) [] = .error .type := by
  render_stage [Natsuzora.Node.text "<a onclick=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- first context error stops the render -/
example : render "<a onclick=\"{[ x ]}\">{[ y ]}" (.obj [("x", .str "f")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a onclick=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">", Natsuzora.Node.var ["y"] (Natsuzora.Modifier.none)]

end Natsuzora
