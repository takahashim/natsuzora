import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `golden.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- variable is HTML-escaped -/
example : render "{[ x ]}" (.obj [("x", .str "a<b&\"'")]) [] = .ok "a&lt;b&amp;&quot;&#39;" := by
  render_stage [Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)]

/-- unsecure is not escaped -/
example : render "{[!unsecure x ]}" (.obj [("x", .str "<b>")]) [] = .ok "<b>" := by
  render_stage [Natsuzora.Node.unsecure ["x"]]

/-- nullable modifier prints null as empty -/
example : render "{[ x? ]}" (.obj [("x", .null)]) [] = .ok "" := by
  render_stage [Natsuzora.Node.var ["x"] (Natsuzora.Modifier.nullable)]

/-- null without a modifier is a type error -/
example : render "{[ x ]}" (.obj [("x", .null)]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)]

/-- required modifier rejects an empty string -/
example : render "{[ x! ]}" (.obj [("x", .str "")]) [] = .error .type := by
  render_stage [Natsuzora.Node.var ["x"] (Natsuzora.Modifier.required)]

/-- required modifier accepts zero -/
example : render "{[ x! ]}" (.obj [("x", .int (0))]) [] = .ok "0" := by
  render_stage [Natsuzora.Node.var ["x"] (Natsuzora.Modifier.required)]

/-- the string 0 is truthy -/
example : render "{[#if x]}T{[#else]}F{[/if]}" (.obj [("x", .str "0")]) [] = .ok "T" := by
  render_stage [Natsuzora.Node.ifN ["x"] [Natsuzora.Node.text "T"] (some [Natsuzora.Node.text "F"])]

/-- the integer 0 is falsy -/
example : render "{[#if x]}T{[#else]}F{[/if]}" (.obj [("x", .int (0))]) [] = .ok "F" := by
  render_stage [Natsuzora.Node.ifN ["x"] [Natsuzora.Node.text "T"] (some [Natsuzora.Node.text "F"])]

/-- unless runs for an empty array -/
example : render "{[#unless x]}U{[/unless]}" (.obj [("x", .arr [])]) [] = .ok "U" := by
  render_stage [Natsuzora.Node.unlessN ["x"] [Natsuzora.Node.text "U"]]

/-- each repeats the body -/
example : render "{[#each xs as v]}<{[ v ]}>{[/each]}" (.obj [("xs", .arr [.str "a", .str "b"])]) [] = .ok "<a><b>" := by
  render_stage [Natsuzora.Node.eachN ["xs"] "v" [Natsuzora.Node.text "<", Natsuzora.Node.var ["v"] (Natsuzora.Modifier.none), Natsuzora.Node.text ">"]]

/-- delimiter escape -/
example : render "{[{]}" (.obj []) [] = .ok "{[" := by
  render_stage [Natsuzora.Node.text "{["]

/-- comment is dropped -/
example : render "a{[% c ]}b" (.obj []) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.text "b"]

/-- trim removes a blank line -/
example : render "a\n  {[- x -]}  \nb" (.obj [("x", .str "X")]) [] = .ok "a\nXb" := by
  render_stage [Natsuzora.Node.text "a\n", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "b"]

/-- include argument may repeat a caller variable -/
example : render "{[!include /p x=y ]}" (.obj [("x", .str "X"), ("y", .str "Y")]) [("/p", "{[ x ]}")] = .ok "Y" := by
  render_stageP [Natsuzora.Node.includeN "/p" [("x", ["y"])]] [("/p", Except.ok [Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)])]

/-- each variable cannot shadow a root key -/
example : render "{[#each xs as x]}{[/each]}" (.obj [("x", .str "X"), ("xs", .arr [.int (1)])]) [] = .error .shadowing := by
  render_stage [Natsuzora.Node.eachN ["xs"] "x" []]

/-- undefined variable -/
example : render "{[ y ]}" (.obj []) [] = .error .undefinedVariable := by
  render_stage [Natsuzora.Node.var ["y"] (Natsuzora.Modifier.none)]

/-- unclosed tag -/
example : render "a{[" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- reserved word as a variable -/
example : render "{[ if ]}" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- unbalanced block -/
example : render "{[#if x]}" (.obj [("x", .bool true)]) [] = .error .parse := by
  render_stage_fail

/-- a number that is not an integer is a type error -/
example : render "" (.obj [("x", .float)]) [] = .error .type := by
  render_stage []

/-- a syntax error is reported before the data check -/
example : render "{[#if x]}" (.obj [("x", .float)]) [] = .error .parse := by
  render_stage_fail

end Natsuzora
