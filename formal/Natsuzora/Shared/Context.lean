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

/-- doctype then text -/
example : render "<!DOCTYPE html><p>{[ x ]}</p>" (.obj [("x", .str "t")]) [] = .ok "<!DOCTYPE html><p>t</p>" := by
  render_stage [Natsuzora.Node.text "<!DOCTYPE html><p>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</p>"]

/-- textarea content -/
example : render "<textarea>{[ x ]}</textarea>" (.obj [("x", .str "</textarea><script>")]) [] = .ok "<textarea>&lt;/textarea&gt;&lt;script&gt;</textarea>" := by
  render_stage [Natsuzora.Node.text "<textarea>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</textarea>"]

/-- title content -/
example : render "<title>{[ x ]}</title>" (.obj [("x", .str "t")]) [] = .ok "<title>t</title>" := by
  render_stage [Natsuzora.Node.text "<title>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</title>"]

/-- less-than in text is not a tag -/
example : render "a < b {[ x ]}" (.obj [("x", .str "t")]) [] = .ok "a < b t" := by
  render_stage [Natsuzora.Node.text "a < b ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)]

/-- bogus comment -/
example : render "<?x {[ x ]}>" (.obj [("x", .str "t")]) [] = .ok "<?x t>" := by
  render_stage [Natsuzora.Node.text "<?x ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text ">"]

/-- unquoted attribute value -/
example : render "<a title={[ x ]}>" (.obj [("x", .str "t")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a title=", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text ">"]

/-- inside a tag -/
example : render "<a {[ x ]}>" (.obj [("x", .str "title")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text ">"]

/-- tag name -/
example : render "<{[ x ]}>" (.obj [("x", .str "b")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text ">"]

/-- attribute name -/
example : render "<a {[ x ]}=\"1\">" (.obj [("x", .str "id")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "=\"1\">"]

/-- event handler -/
example : render "<a onclick=\"{[ x ]}\">" (.obj [("x", .str "f()")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a onclick=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- event handler, upper case -/
example : render "<a ONCLICK=\"{[ x ]}\">" (.obj [("x", .str "f()")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a ONCLICK=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- event handler, data- prefix -/
example : render "<a data-onclick=\"{[ x ]}\">" (.obj [("x", .str "f()")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a data-onclick=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- srcdoc -/
example : render "<iframe srcdoc=\"{[ x ]}\"></iframe>" (.obj [("x", .str "t")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<iframe srcdoc=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\"></iframe>"]

/-- script element content -/
example : render "<script>var n = {[ n ]};</script>" (.obj [("n", .int (1))]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<script>var n = ", Natsuzora.Node.var ["n"] (Natsuzora.Modifier.none), Natsuzora.Node.text ";</script>"]

/-- style element content -/
example : render "<style>p { color: {[ c ]} }</style>" (.obj [("c", .str "red")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<style>p { color: ", Natsuzora.Node.var ["c"] (Natsuzora.Modifier.none), Natsuzora.Node.text " }</style>"]

/-- script content with upper-case tag -/
example : render "<SCRIPT>{[ x ]}</SCRIPT>" (.obj [("x", .str "1")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<SCRIPT>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</SCRIPT>"]

/-- after the script ends -/
example : render "<script>a<b</script><p>{[ x ]}</p>" (.obj [("x", .str "t")]) [] = .ok "<script>a<b</script><p>t</p>" := by
  render_stage [Natsuzora.Node.text "<script>a<b</script><p>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</p>"]

/-- html comment -/
example : render "<!-- {[ x ]} -->" (.obj [("x", .str "c")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<!-- ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text " -->"]

/-- after a comment -/
example : render "<!-- c --><p>{[ x ]}</p>" (.obj [("x", .str "t")]) [] = .ok "<!-- c --><p>t</p>" := by
  render_stage [Natsuzora.Node.text "<!-- c --><p>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</p>"]

/-- script src -/
example : render "<script src=\"{[ x ]}\"></script>" (.obj [("x", .str "/a.js")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<script src=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\"></script>"]

/-- base href -/
example : render "<base href=\"{[ x ]}\">" (.obj [("x", .str "/")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<base href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- script src, data- prefix -/
example : render "<script data-src=\"{[ x ]}\"></script>" (.obj [("x", .str "/a.js")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<script data-src=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\"></script>"]

/-- svg animate to -/
example : render "<svg><animate attributeName=\"href\" to=\"{[ x ]}\"/></svg>" (.obj [("x", .str "a")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<svg><animate attributeName=\"href\" to=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\"/></svg>"]

/-- unclosed tag at the end -/
example : render "<a title=\"{[ x ]}" (.obj [("x", .str "t")]) [] = .ok "<a title=\"t" := by
  render_stage [Natsuzora.Node.text "<a title=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)]

/-- https url -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "https://example.com/")]) [] = .ok "<a href=\"https://example.com/\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- http url upper case -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "HTTP://example.com/")]) [] = .ok "<a href=\"HTTP://example.com/\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- mailto url -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "mailto:a@example.com")]) [] = .ok "<a href=\"mailto:a@example.com\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- tel url -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "tel:+81-3")]) [] = .ok "<a href=\"tel:+81-3\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- relative url -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "/a/b?c=d")]) [] = .ok "<a href=\"/a/b?c=d\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- relative url with a colon -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "a/b:c")]) [] = .ok "<a href=\"a/b:c\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- query with a colon -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "?a=b:c")]) [] = .ok "<a href=\"?a=b:c\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- fragment with a colon -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "#a:b")]) [] = .ok "<a href=\"#a:b\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- javascript url -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "javascript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- javascript url upper case -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "JavaScript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- javascript url with leading space -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str " javascript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- javascript url with a tab -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "java\tscript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- javascript url with a newline -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "java\nscript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- vbscript url -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "vbscript:x")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- data url -/
example : render "<img src=\"{[ x ]}\">" (.obj [("x", .str "data:text/html,x")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<img src=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- unknown scheme -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "foo:bar")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- empty url -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "")]) [] = .ok "<a href=\"\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- url after a fixed prefix -/
example : render "<a href=\"/items/{[ x ]}\">" (.obj [("x", .str "javascript:alert(1)")]) [] = .ok "<a href=\"/items/javascript:alert(1)\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"/items/", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- url after a query -/
example : render "<a href=\"?q={[ x ]}\">" (.obj [("x", .str "a:b")]) [] = .ok "<a href=\"?q=a:b\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"?q=", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- url after a scheme in the template -/
example : render "<a href=\"https://{[ x ]}\">" (.obj [("x", .str "javascript:x")]) [] = .ok "<a href=\"https://javascript:x\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"https://", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- scheme prefix in the template -/
example : render "<a href=\"ja{[ x ]}\">" (.obj [("x", .str "vascript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"ja", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- scheme prefix in the template, allowed -/
example : render "<a href=\"ht{[ x ]}\">" (.obj [("x", .str "tps://example.com/")]) [] = .ok "<a href=\"https://example.com/\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"ht", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- scheme after the data -/
example : render "<a href=\"{[ x ]}script:alert(1)\">" (.obj [("x", .str "java")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "script:alert(1)\">"]

/-- slash after the data -/
example : render "<a href=\"{[ x ]}/a:b\">" (.obj [("x", .str "c")]) [] = .ok "<a href=\"c/a:b\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "/a:b\">"]

/-- second interpolation after the data -/
example : render "<a href=\"{[ a ]}{[ b ]}\">" (.obj [("a", .str "java"), ("b", .str "script:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["a"] (Natsuzora.Modifier.none), Natsuzora.Node.var ["b"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- second interpolation after a slash -/
example : render "<a href=\"{[ a ]}/{[ b ]}\">" (.obj [("a", .str "x"), ("b", .str "y:z")]) [] = .ok "<a href=\"x/y:z\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["a"] (Natsuzora.Modifier.none), Natsuzora.Node.text "/", Natsuzora.Node.var ["b"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- character reference before the data -/
example : render "<a href=\"&#x6A;ava{[ x ]}\">" (.obj [("x", .str "script:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"&#x6A;ava", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- character reference after a slash -/
example : render "<a href=\"/a&amp;{[ x ]}\">" (.obj [("x", .str "b")]) [] = .ok "<a href=\"/a&amp;b\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"/a&amp;", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- character reference after the data -/
example : render "<a href=\"{[ x ]}&amp;b\">" (.obj [("x", .str "a")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "&amp;b\">"]

/-- leading space in the template -/
example : render "<a href=\" {[ x ]}\">" (.obj [("x", .str "javascript:x")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\" ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- formaction -/
example : render "<button formaction=\"{[ x ]}\">" (.obj [("x", .str "javascript:x")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<button formaction=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- data attribute as url -/
example : render "<a data-href=\"{[ x ]}\">" (.obj [("x", .str "javascript:x")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a data-href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- custom url attribute -/
example : render "<img data-image-url=\"{[ x ]}\">" (.obj [("x", .str "javascript:x")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<img data-image-url=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- xlink href -/
example : render "<svg><a xlink:href=\"{[ x ]}\"></a></svg>" (.obj [("x", .str "javascript:x")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<svg><a xlink:href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\"></a></svg>"]

/-- xmlns attribute -/
example : render "<svg xmlns:x=\"{[ x ]}\"></svg>" (.obj [("x", .str "javascript:x")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<svg xmlns:x=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\"></svg>"]

/-- url in a plain attribute -/
example : render "<a title=\"{[ x ]}\">" (.obj [("x", .str "javascript:x")]) [] = .ok "<a title=\"javascript:x\">" := by
  render_stage [Natsuzora.Node.text "<a title=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- integer url -/
example : render "<a href=\"{[ n ]}\">" (.obj [("n", .int (1))]) [] = .ok "<a href=\"1\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["n"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- css value -/
example : render "<p style=\"width: {[ w ]}%\">" (.obj [("w", .str "50")]) [] = .ok "<p style=\"width: 50%\">" := by
  render_stage [Natsuzora.Node.text "<p style=\"width: ", Natsuzora.Node.var ["w"] (Natsuzora.Modifier.none), Natsuzora.Node.text "%\">"]

/-- css color -/
example : render "<p style=\"color: {[ c ]}\">" (.obj [("c", .str "#ff0000")]) [] = .ok "<p style=\"color: #ff0000\">" := by
  render_stage [Natsuzora.Node.text "<p style=\"color: ", Natsuzora.Node.var ["c"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- css font list -/
example : render "<p style=\"font-family: {[ f ]}\">" (.obj [("f", .str "Helvetica, sans-serif")]) [] = .ok "<p style=\"font-family: Helvetica, sans-serif\">" := by
  render_stage [Natsuzora.Node.text "<p style=\"font-family: ", Natsuzora.Node.var ["f"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- css declaration -/
example : render "<p style=\"color: {[ c ]}\">" (.obj [("c", .str "red; position: fixed")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<p style=\"color: ", Natsuzora.Node.var ["c"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- css function -/
example : render "<p style=\"background: {[ c ]}\">" (.obj [("c", .str "url(https://example.com/)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<p style=\"background: ", Natsuzora.Node.var ["c"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- css comment -/
example : render "<p style=\"color: {[ c ]}\">" (.obj [("c", .str "red /* x */")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<p style=\"color: ", Natsuzora.Node.var ["c"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- css hyphens -/
example : render "<p style=\"color: {[ c ]}\">" (.obj [("c", .str "a--b")]) [] = .ok "<p style=\"color: a--b\">" := by
  render_stage [Natsuzora.Node.text "<p style=\"color: ", Natsuzora.Node.var ["c"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- css words -/
example : render "<p style=\"width: {[ c ]}\">" (.obj [("c", .str "expression x")]) [] = .ok "<p style=\"width: expression x\">" := by
  render_stage [Natsuzora.Node.text "<p style=\"width: ", Natsuzora.Node.var ["c"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- css escape -/
example : render "<p style=\"color: {[ c ]}\">" (.obj [("c", .str "\\72 ed")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<p style=\"color: ", Natsuzora.Node.var ["c"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- css quote -/
example : render "<p style=\"font-family: {[ c ]}\">" (.obj [("c", .str "'a'")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<p style=\"font-family: ", Natsuzora.Node.var ["c"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- css colon -/
example : render "<p style=\"color: {[ c ]}\">" (.obj [("c", .str "red:blue")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<p style=\"color: ", Natsuzora.Node.var ["c"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- css important -/
example : render "<p style=\"color: {[ c ]}\">" (.obj [("c", .str "red !important")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<p style=\"color: ", Natsuzora.Node.var ["c"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- css value with a semicolon in the template -/
example : render "<p style=\"color: {[ c ]};\">" (.obj [("c", .str "#aabbcc")]) [] = .ok "<p style=\"color: #aabbcc;\">" := by
  render_stage [Natsuzora.Node.text "<p style=\"color: ", Natsuzora.Node.var ["c"] (Natsuzora.Modifier.none), Natsuzora.Node.text ";\">"]

/-- css non-ascii -/
example : render "<p style=\"font-family: {[ c ]}\">" (.obj [("c", .str "游ゴシック")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<p style=\"font-family: ", Natsuzora.Node.var ["c"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- optional attribute -/
example : render "<a {[#if c]}class=\"c\"{[/if]} title=\"{[ t ]}\">" (.obj [("c", .bool true), ("t", .str "x")]) [] = .ok "<a class=\"c\" title=\"x\">" := by
  render_stage [Natsuzora.Node.text "<a ", Natsuzora.Node.ifN ["c"] [Natsuzora.Node.text "class=\"c\""] none, Natsuzora.Node.text " title=\"", Natsuzora.Node.var ["t"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- branches in different places -/
example : render "<a {[#if c]}title=\"{[/if]}x\">" (.obj [("c", .bool true)]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a ", Natsuzora.Node.ifN ["c"] [Natsuzora.Node.text "title=\""] none, Natsuzora.Node.text "x\">"]

/-- branch inside a url -/
example : render "<a href=\"{[#if c]}/a/{[#else]}/b{[/if]}{[ x ]}\">" (.obj [("c", .bool false), ("x", .str "y:z")]) [] = .ok "<a href=\"/by:z\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.ifN ["c"] [Natsuzora.Node.text "/a/"] (some [Natsuzora.Node.text "/b"]), Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- branch inside a url, both at the head -/
example : render "<a href=\"{[#if c]}{[#else]}{[/if]}{[ x ]}\">" (.obj [("c", .bool true), ("x", .str "javascript:x")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.ifN ["c"] [] (some []), Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- unless body opens a tag -/
example : render "{[#unless c]}<a {[/unless]}x" (.obj [("c", .bool true)]) [] = .error .context := by
  render_stage [Natsuzora.Node.unlessN ["c"] [Natsuzora.Node.text "<a "], Natsuzora.Node.text "x"]

/-- error in a branch not taken -/
example : render "{[#if c]}<a onclick=\"{[ x ]}\">{[/if]}" (.obj [("c", .bool false), ("x", .str "f")]) [] = .error .context := by
  render_stage [Natsuzora.Node.ifN ["c"] [Natsuzora.Node.text "<a onclick=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"] none]

/-- each body in text -/
example : render "<ul>{[#each xs as x]}<li>{[ x ]}</li>{[/each]}</ul>" (.obj [("xs", .arr [.str "a", .str "b"])]) [] = .ok "<ul><li>a</li><li>b</li></ul>" := by
  render_stage [Natsuzora.Node.text "<ul>", Natsuzora.Node.eachN ["xs"] "x" [Natsuzora.Node.text "<li>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</li>"], Natsuzora.Node.text "</ul>"]

/-- each body not run -/
example : render "{[#each xs as x]}<a title=\"{[/each]}" (.obj [("xs", .arr [])]) [] = .error .context := by
  render_stage [Natsuzora.Node.eachN ["xs"] "x" [Natsuzora.Node.text "<a title=\""]]

/-- each in a url -/
example : render "<a href=\"{[#each xs as x]}{[ x ]}{[/each]}\">" (.obj [("xs", .arr [.str "a", .str "b:c"])]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.eachN ["xs"] "x" [Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)], Natsuzora.Node.text "\">"]

/-- each in a url, first item -/
example : render "<a href=\"{[#each xs as x]}{[ x ]}{[/each]}\">" (.obj [("xs", .arr [.str "javascript:x"])]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.eachN ["xs"] "x" [Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)], Natsuzora.Node.text "\">"]

/-- each in a class -/
example : render "<a class=\"{[#each xs as x]}{[ x ]} {[/each]}\">" (.obj [("xs", .arr [.str "a", .str "b"])]) [] = .ok "<a class=\"a b \">" := by
  render_stage [Natsuzora.Node.text "<a class=\"", Natsuzora.Node.eachN ["xs"] "x" [Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text " "], Natsuzora.Node.text "\">"]

/-- unsecure in text -/
example : render "<p>{[!unsecure h ]}</p>" (.obj [("h", .str "<b>")]) [] = .ok "<p><b></p>" := by
  render_stage [Natsuzora.Node.text "<p>", Natsuzora.Node.unsecure ["h"], Natsuzora.Node.text "</p>"]

/-- unsecure in an attribute -/
example : render "<a title=\"{[!unsecure h ]}\">" (.obj [("h", .str "x")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a title=\"", Natsuzora.Node.unsecure ["h"], Natsuzora.Node.text "\">"]

/-- unsecure in a tag -/
example : render "<a {[!unsecure h ]}>" (.obj [("h", .str "x")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a ", Natsuzora.Node.unsecure ["h"], Natsuzora.Node.text ">"]

/-- include in text -/
example : render "<p>{[!include /p x=y ]}</p>" (.obj [("y", .str "Y")]) [("/p", "<b>{[ x ]}</b>")] = .ok "<p><b>Y</b></p>" := by
  render_stageP [Natsuzora.Node.text "<p>", Natsuzora.Node.includeN "/p" [("x", ["y"])], Natsuzora.Node.text "</p>"] [("/p", Except.ok [Natsuzora.Node.text "<b>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</b>"])]

/-- include in an attribute -/
example : render "<a title=\"{[!include /p ]}\">" (.obj []) [("/p", "x")] = .error .context := by
  render_stageP [Natsuzora.Node.text "<a title=\"", Natsuzora.Node.includeN "/p" [], Natsuzora.Node.text "\">"] [("/p", Except.ok [Natsuzora.Node.text "x"])]

/-- partial that ends in a tag -/
example : render "{[!include /p ]}x" (.obj []) [("/p", "<a ")] = .error .context := by
  render_stageP [Natsuzora.Node.includeN "/p" [], Natsuzora.Node.text "x"] [("/p", Except.ok [Natsuzora.Node.text "<a "])]

/-- partial with an error not taken -/
example : render "{[#if c]}{[!include /p ]}{[/if]}" (.obj [("c", .bool false)]) [("/p", "<a ")] = .ok "" := by
  render_stageP [Natsuzora.Node.ifN ["c"] [Natsuzora.Node.includeN "/p" []] none] [("/p", Except.ok [Natsuzora.Node.text "<a "])]

/-- partial with an event handler -/
example : render "{[!include /p ]}" (.obj [("x", .str "f")]) [("/p", "<a onclick=\"{[ x ]}\">")] = .error .context := by
  render_stageP [Natsuzora.Node.includeN "/p" []] [("/p", Except.ok [Natsuzora.Node.text "<a onclick=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"])]

/-- context before data -/
example : render "<a onclick=\"{[ x ]}\">" (.int (1)) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a onclick=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- js attribute, template text -/
example : render "<script src=\"x&amp;y\"></script>" (.obj []) [] = .ok "<script src=\"x&amp;y\"></script>" := by
  render_stage [Natsuzora.Node.text "<script src=\"x&amp;y\"></script>"]

/-- js attribute, text after a slash -/
example : render "<script src=\"/a.js?x&amp;y\"></script>" (.obj []) [] = .ok "<script src=\"/a.js?x&amp;y\"></script>" := by
  render_stage [Natsuzora.Node.text "<script src=\"/a.js?x&amp;y\"></script>"]

/-- js attribute, branch in the value -/
example : render "<base href=\"{[#if a]}a{[/if]}b\">" (.obj [("a", .bool true)]) [] = .ok "<base href=\"ab\">" := by
  render_stage [Natsuzora.Node.text "<base href=\"", Natsuzora.Node.ifN ["a"] [Natsuzora.Node.text "a"] none, Natsuzora.Node.text "b\">"]

/-- js attribute, colon after a branch -/
example : render "<base href=\"{[#if a]}a{[/if]}:b\">" (.obj [("a", .bool true)]) [] = .ok "<base href=\"a:b\">" := by
  render_stage [Natsuzora.Node.text "<base href=\"", Natsuzora.Node.ifN ["a"] [Natsuzora.Node.text "a"] none, Natsuzora.Node.text ":b\">"]

/-- forbid: a url attribute keeps the rules for its text -/
example : render "<a href=\"x&amp;y\">" (.obj []) [] ⟨["href".toList], [], []⟩ = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"x&amp;y\">"]

/-- event handler, template text -/
example : render "<a onclick=\"a&amp;b\">" (.obj []) [] = .ok "<a onclick=\"a&amp;b\">" := by
  render_stage [Natsuzora.Node.text "<a onclick=\"a&amp;b\">"]

/-- forbid: style -/
example : render "<p style=\"color: {[ c ]}\">" (.obj [("c", .str "red")]) [] ⟨["style".toList], [], []⟩ = .error .context := by
  render_stage [Natsuzora.Node.text "<p style=\"color: ", Natsuzora.Node.var ["c"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- forbid: framework prefix -/
example : render "<a x-on:click=\"{[ x ]}\">" (.obj [("x", .str "f")]) [] ⟨[], ["x-on:".toList], []⟩ = .error .context := by
  render_stage [Natsuzora.Node.text "<a x-on:click=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- forbid: names are case-insensitive -/
example : render "<a hx-on=\"{[ x ]}\">" (.obj [("x", .str "f")]) [] ⟨["HX-ON".toList], [], []⟩ = .error .context := by
  render_stage [Natsuzora.Node.text "<a hx-on=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- forbid: other attributes are not affected -/
example : render "<a title=\"{[ x ]}\">" (.obj [("x", .str "t")]) [] ⟨["href".toList], [], []⟩ = .ok "<a title=\"t\">" := by
  render_stage [Natsuzora.Node.text "<a title=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- forbid: compared after data- -/
example : render "<a data-hx-get=\"{[ x ]}\">" (.obj [("x", .str "/a")]) [] ⟨[], ["hx-".toList], []⟩ = .error .context := by
  render_stage [Natsuzora.Node.text "<a data-hx-get=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- forbid: a name compared after data- -/
example : render "<a data-hx-get=\"{[ x ]}\">" (.obj [("x", .str "/a")]) [] ⟨["hx-get".toList], [], []⟩ = .error .context := by
  render_stage [Natsuzora.Node.text "<a data-hx-get=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- doctype then url -/
example : render "<!DOCTYPE html><a href=\"{[ x ]}\">" (.obj [("x", .str "javascript:x")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<!DOCTYPE html><a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- raw text ends with an upper-case end tag -/
example : render "<textarea></TEXTAREA><a href=\"{[ x ]}\">" (.obj [("x", .str "javascript:x")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<textarea></TEXTAREA><a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- interpolation inside a raw text end tag -/
example : render "<textarea></te{[ x ]}xtarea><a title=\"</textarea><img src=x onerror={[ y ]} \">" (.obj [("x", .str "z"), ("y", .str "alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<textarea></te", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "xtarea><a title=\"</textarea><img src=x onerror=", Natsuzora.Node.var ["y"] (Natsuzora.Modifier.none), Natsuzora.Node.text " \">"]

/-- interpolation after a lone < in raw text -/
example : render "<title>a<{[ x ]}/title>" (.obj [("x", .str "")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<title>a<", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "/title>"]

/-- interpolation after a broken end tag in raw text -/
example : render "<textarea></tex {[ x ]}</textarea>" (.obj [("x", .str "a")]) [] = .ok "<textarea></tex a</textarea>" := by
  render_stage [Natsuzora.Node.text "<textarea></tex ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</textarea>"]

/-- noscript content -/
example : render "<noscript>{[ x ]}</noscript>" (.obj [("x", .str "</noscript><b>")]) [] = .ok "<noscript>&lt;/noscript&gt;&lt;b&gt;</noscript>" := by
  render_stage [Natsuzora.Node.text "<noscript>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</noscript>"]

/-- noscript is not raw text: unquoted attribute -/
example : render "<noscript><img src={[ x ]}></noscript>" (.obj [("x", .str "a")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<noscript><img src=", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "></noscript>"]

/-- noscript is not raw text: javascript url -/
example : render "<noscript><iframe src=\"{[ x ]}\"></iframe></noscript>" (.obj [("x", .str "javascript:alert(1)")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<noscript><iframe src=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\"></iframe></noscript>"]

/-- noscript is not raw text: event handler -/
example : render "<NoScript><a onclick=\"{[ x ]}\">a</a></NoScript>" (.obj [("x", .str "f()")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<NoScript><a onclick=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">a</a></NoScript>"]

/-- noscript is not raw text: checked url -/
example : render "<noscript><img src=\"{[ x ]}\" alt=\"{[ y ]}\"></noscript>" (.obj [("x", .str "https://example.com/p.gif"), ("y", .str "a\"b")]) [] = .ok "<noscript><img src=\"https://example.com/p.gif\" alt=\"a&quot;b\"></noscript>" := by
  render_stage [Natsuzora.Node.text "<noscript><img src=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\" alt=\"", Natsuzora.Node.var ["y"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\"></noscript>"]

/-- raw text in noscript -/
example : render "<noscript><textarea>{[ x ]}</textarea></noscript>{[ x ]}" (.obj [("x", .str "<")]) [] = .ok "<noscript><textarea>&lt;</textarea></noscript>&lt;" := by
  render_stage [Natsuzora.Node.text "<noscript><textarea>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</textarea></noscript>", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)]

/-- branch inside a url, after a slash or at the head -/
example : render "<a href=\"{[#if c]}/{[/if]}{[ x ]}\">" (.obj [("c", .bool false), ("x", .str "http://x")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.ifN ["c"] [Natsuzora.Node.text "/"] none, Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- each in a url, scheme in the first item -/
example : render "<a href=\"{[#each xs as x]}{[ x ]}{[/each]}\">" (.obj [("xs", .arr [.str "http://x"])]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.eachN ["xs"] "x" [Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)], Natsuzora.Node.text "\">"]

/-- https url with a tab -/
example : render "<a href=\"{[ x ]}\">" (.obj [("x", .str "ht\ttp://x")]) [] = .ok "<a href=\"ht\ttp://x\">" := by
  render_stage [Natsuzora.Node.text "<a href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- allow: data-to is a script attribute by default -/
example : render "<a data-to=\"{[ x ]}\">" (.obj [("x", .str "t")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a data-to=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- allow: data-to named -/
example : render "<a data-to=\"{[ x ]}\">" (.obj [("x", .str "t")]) [] ⟨[], [], ["data-to".toList]⟩ = .ok "<a data-to=\"t\">" := by
  render_stage [Natsuzora.Node.text "<a data-to=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- allow: names are case-insensitive -/
example : render "<a DATA-From=\"{[ x ]}\">" (.obj [("x", .str "t")]) [] ⟨[], [], ["Data-FROM".toList]⟩ = .ok "<a DATA-From=\"t\">" := by
  render_stage [Natsuzora.Node.text "<a DATA-From=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- allow: only the named attribute -/
example : render "<a data-by=\"{[ x ]}\">" (.obj [("x", .str "t")]) [] ⟨[], [], ["data-to".toList]⟩ = .error .context := by
  render_stage [Natsuzora.Node.text "<a data-by=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- allow: data-onclick named -/
example : render "<a data-onclick=\"{[ x ]}\">" (.obj [("x", .str "f()")]) [] ⟨[], [], ["data-onclick".toList]⟩ = .ok "<a data-onclick=\"f()\">" := by
  render_stage [Natsuzora.Node.text "<a data-onclick=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- allow: onclick cannot be named -/
example : render "<a onclick=\"{[ x ]}\">" (.obj [("x", .str "f()")]) [] ⟨[], [], ["onclick".toList]⟩ = .error .context := by
  render_stage [Natsuzora.Node.text "<a onclick=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- allow: srcdoc cannot be named -/
example : render "<iframe srcdoc=\"{[ x ]}\">" (.obj [("x", .str "<b>")]) [] ⟨[], [], ["srcdoc".toList]⟩ = .error .context := by
  render_stage [Natsuzora.Node.text "<iframe srcdoc=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- allow: script src cannot be named -/
example : render "<script src=\"{[ x ]}\"></script>" (.obj [("x", .str "/a.js")]) [] ⟨[], [], ["src".toList, "data-src-x".toList]⟩ = .error .context := by
  render_stage [Natsuzora.Node.text "<script src=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\"></script>"]

/-- allow: a named data- attribute still takes the URL rules -/
example : render "<a data-href=\"{[ x ]}\">" (.obj [("x", .str "javascript:alert(1)")]) [] ⟨[], [], ["data-href".toList]⟩ = .error .context := by
  render_stage [Natsuzora.Node.text "<a data-href=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- allow: a named data- attribute that is also a URL attribute keeps the URL rules -/
example : render "<a data-onurl=\"{[ x ]}\">" (.obj [("x", .str "javascript:alert(1)")]) [] ⟨[], [], ["data-onurl".toList]⟩ = .error .context := by
  render_stage [Natsuzora.Node.text "<a data-onurl=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- allow: a named data- attribute that is also a URL attribute takes a relative URL -/
example : render "<a data-onurl=\"{[ x ]}\">" (.obj [("x", .str "/a")]) [] ⟨[], [], ["data-onurl".toList]⟩ = .ok "<a data-onurl=\"/a\">" := by
  render_stage [Natsuzora.Node.text "<a data-onurl=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- allow: data-onurl is a script attribute by default -/
example : render "<a data-onurl=\"{[ x ]}\">" (.obj [("x", .str "/a")]) [] = .error .context := by
  render_stage [Natsuzora.Node.text "<a data-onurl=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- allow: a named data- attribute of script keeps the URL rules -/
example : render "<script data-src=\"{[ x ]}\"></script>" (.obj [("x", .str "javascript:alert(1)")]) [] ⟨[], [], ["data-src".toList]⟩ = .error .context := by
  render_stage [Natsuzora.Node.text "<script data-src=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\"></script>"]

/-- allow: the URL rules read the template text of a named data- attribute -/
example : render "<a data-onurl=\"&#x6A;ava{[ x ]}\">" (.obj [("x", .str "script:alert(1)")]) [] ⟨[], [], ["data-onurl".toList]⟩ = .error .context := by
  render_stage [Natsuzora.Node.text "<a data-onurl=\"&#x6A;ava", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

/-- allow: the template text of a script attribute is not read as a URL -/
example : render "<a data-onurl=\"&amp;x\">" (.obj []) [] = .ok "<a data-onurl=\"&amp;x\">" := by
  render_stage [Natsuzora.Node.text "<a data-onurl=\"&amp;x\">"]

/-- allow: a forbidden attribute stays forbidden -/
example : render "<a data-to=\"{[ x ]}\">" (.obj [("x", .str "t")]) [] ⟨["data-to".toList], [], ["data-to".toList]⟩ = .error .context := by
  render_stage [Natsuzora.Node.text "<a data-to=\"", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "\">"]

end Natsuzora
