import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `tests/include.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- basic include -/
example : render "{[!include /simple ]}" (.obj []) [("/simple", "Hello from partial")] = .ok "Hello from partial" := by
  render_stageP [Natsuzora.Node.includeN "/simple" []] [("/simple", Except.ok [Natsuzora.Node.text "Hello from partial"])]

/-- include with nested path -/
example : render "{[!include /components/header ]}" (.obj []) [("/components/header", "Header Content")] = .ok "Header Content" := by
  render_stageP [Natsuzora.Node.includeN "/components/header" []] [("/components/header", Except.ok [Natsuzora.Node.text "Header Content"])]

/-- include with argument -/
example : render "{[!include /greeting name=user ]}" (.obj [("user", .str "Alice")]) [("/greeting", "Hello, {[ name ]}!")] = .ok "Hello, Alice!" := by
  render_stageP [Natsuzora.Node.includeN "/greeting" [("name", ["user"])]] [("/greeting", Except.ok [Natsuzora.Node.text "Hello, ", Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none), Natsuzora.Node.text "!"])]

/-- include with multiple arguments -/
example : render "{[!include /card title=cardTitle body=cardBody ]}" (.obj [("cardTitle", .str "Title"), ("cardBody", .str "Body")]) [("/card", "[{[ title ]}] {[ body ]}")] = .ok "[Title] Body" := by
  render_stageP [Natsuzora.Node.includeN "/card" [("title", ["cardTitle"]), ("body", ["cardBody"])]] [("/card", Except.ok [Natsuzora.Node.text "[", Natsuzora.Node.var ["title"] (Natsuzora.Modifier.none), Natsuzora.Node.text "] ", Natsuzora.Node.var ["body"] (Natsuzora.Modifier.none)])]

/-- include with path argument -/
example : render "{[!include /user name=user.name ]}" (.obj [("user", .obj [("name", .str "Bob")])]) [("/user", "User: {[ name ]}")] = .ok "User: Bob" := by
  render_stageP [Natsuzora.Node.includeN "/user" [("name", ["user", "name"])]] [("/user", Except.ok [Natsuzora.Node.text "User: ", Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none)])]

/-- include in if block -/
example : render "{[#if show]}{[!include /content ]}{[/if]}" (.obj [("show", .bool true)]) [("/content", "Shown")] = .ok "Shown" := by
  render_stageP [Natsuzora.Node.ifN ["show"] [Natsuzora.Node.includeN "/content" []] none] [("/content", Except.ok [Natsuzora.Node.text "Shown"])]

/-- include in each block -/
example : render "{[#each items as item]}{[!include /item value=item ]}{[/each]}" (.obj [("items", .arr [.str "a", .str "b"])]) [("/item", "[{[ value ]}]")] = .ok "[a][b]" := by
  render_stageP [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.includeN "/item" [("value", ["item"])]]] [("/item", Except.ok [Natsuzora.Node.text "[", Natsuzora.Node.var ["value"] (Natsuzora.Modifier.none), Natsuzora.Node.text "]"])]

/-- include allows shadowing -/
example : render "{[!include /shadow name=other ]}" (.obj [("name", .str "original"), ("other", .str "shadowed")]) [("/shadow", "{[ name ]}")] = .ok "shadowed" := by
  render_stageP [Natsuzora.Node.includeN "/shadow" [("name", ["other"])]] [("/shadow", Except.ok [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none)])]

/-- include with variable in partial -/
example : render "{[!include /wrapper ]}" (.obj [("globalVar", .str "global")]) [("/wrapper", "{[ globalVar ]}")] = .ok "global" := by
  render_stageP [Natsuzora.Node.includeN "/wrapper" []] [("/wrapper", Except.ok [Natsuzora.Node.var ["globalVar"] (Natsuzora.Modifier.none)])]

/-- nested includes -/
example : render "{[!include /outer ]}" (.obj []) [("/outer", "Outer[{[!include /inner ]}]"), ("/inner", "Inner")] = .ok "Outer[Inner]" := by
  render_stageP [Natsuzora.Node.includeN "/outer" []] [("/outer", Except.ok [Natsuzora.Node.text "Outer[", Natsuzora.Node.includeN "/inner" [], Natsuzora.Node.text "]"]), ("/inner", Except.ok [Natsuzora.Node.text "Inner"])]

/-- include with whitespace control before -/
example : render "line1\n  {[-!include /content ]}" (.obj []) [("/content", "partial")] = .ok "line1\npartial" := by
  render_stageP [Natsuzora.Node.text "line1\n", Natsuzora.Node.includeN "/content" []] [("/content", Except.ok [Natsuzora.Node.text "partial"])]

/-- include with whitespace control after -/
example : render "{[!include /content -]}\nnext" (.obj []) [("/content", "partial")] = .ok "partialnext" := by
  render_stageP [Natsuzora.Node.includeN "/content" [], Natsuzora.Node.text "next"] [("/content", Except.ok [Natsuzora.Node.text "partial"])]

/-- include with whitespace control both -/
example : render "before\n  {[-!include /content -]}\nafter" (.obj []) [("/content", "partial")] = .ok "before\npartialafter" := by
  render_stageP [Natsuzora.Node.text "before\n", Natsuzora.Node.includeN "/content" [], Natsuzora.Node.text "after"] [("/content", Except.ok [Natsuzora.Node.text "partial"])]

/-- syntax error inside partial is a syntax error -/
example : render "{[!include /broken]}" (.obj [("x", .int (1))]) [("/broken", "{[#if x]}unclosed")] = .error .parse := by
  render_stageP [Natsuzora.Node.includeN "/broken" []] [("/broken", Except.error (Natsuzora.Error.parse))]

/-- include of a missing partial is an include error -/
example : render "{[!include /missing ]}" (.obj []) [] = .error .include := by
  render_stage [Natsuzora.Node.includeN "/missing" []]

/-- include of a missing nested partial is an include error -/
example : render "{[!include /a ]}" (.obj []) [("/a", "{[!include /b ]}")] = .error .include := by
  render_stageP [Natsuzora.Node.includeN "/a" []] [("/a", Except.ok [Natsuzora.Node.includeN "/b" []])]

/-- self include is a cycle -/
example : render "{[!include /a ]}" (.obj []) [("/a", "x{[!include /a ]}")] = .error .include := by
  render_stageP [Natsuzora.Node.includeN "/a" []] [("/a", Except.ok [Natsuzora.Node.text "x", Natsuzora.Node.includeN "/a" []])]

/-- mutual include is a cycle -/
example : render "{[!include /a ]}" (.obj []) [("/a", "{[!include /b ]}"), ("/b", "{[!include /a ]}")] = .error .include := by
  render_stageP [Natsuzora.Node.includeN "/a" []] [("/a", Except.ok [Natsuzora.Node.includeN "/b" []]), ("/b", Except.ok [Natsuzora.Node.includeN "/a" []])]

/-- cycle through a longer chain -/
example : render "{[!include /a ]}" (.obj []) [("/a", "{[!include /b ]}"), ("/b", "{[!include /c ]}"), ("/c", "{[!include /a ]}")] = .error .include := by
  render_stageP [Natsuzora.Node.includeN "/a" []] [("/a", Except.ok [Natsuzora.Node.includeN "/b" []]), ("/b", Except.ok [Natsuzora.Node.includeN "/c" []]), ("/c", Except.ok [Natsuzora.Node.includeN "/a" []])]

/-- same partial twice in a row is not a cycle -/
example : render "{[!include /a ]}{[!include /a ]}" (.obj []) [("/a", "x")] = .ok "xx" := by
  render_stageP [Natsuzora.Node.includeN "/a" [], Natsuzora.Node.includeN "/a" []] [("/a", Except.ok [Natsuzora.Node.text "x"])]

/-- same partial in sibling branches is not a cycle -/
example : render "{[!include /a ]}{[!include /b ]}" (.obj []) [("/a", "{[!include /c ]}"), ("/b", "{[!include /c ]}"), ("/c", "c")] = .ok "cc" := by
  render_stageP [Natsuzora.Node.includeN "/a" [], Natsuzora.Node.includeN "/b" []] [("/a", Except.ok [Natsuzora.Node.includeN "/c" []]), ("/b", Except.ok [Natsuzora.Node.includeN "/c" []]), ("/c", Except.ok [Natsuzora.Node.text "c"])]

/-- partial is loaded only when evaluated -/
example : render "{[#if flag]}{[!include /missing ]}{[/if]}ok" (.obj [("flag", .bool false)]) [] = .ok "ok" := by
  render_stage [Natsuzora.Node.ifN ["flag"] [Natsuzora.Node.includeN "/missing" []] none, Natsuzora.Node.text "ok"]

/-- partial syntax error is reported only when evaluated -/
example : render "{[#if flag]}{[!include /broken ]}{[/if]}ok" (.obj [("flag", .bool false)]) [("/broken", "{[#if x]}")] = .ok "ok" := by
  render_stageP [Natsuzora.Node.ifN ["flag"] [Natsuzora.Node.includeN "/broken" []] none, Natsuzora.Node.text "ok"] [("/broken", Except.error (Natsuzora.Error.parse))]

/-- missing partial is reported before an undefined argument -/
example : render "{[!include /missing v=nothing ]}" (.obj []) [] = .error .include := by
  render_stage [Natsuzora.Node.includeN "/missing" [("v", ["nothing"])]]

/-- undefined argument value -/
example : render "{[!include /a v=nothing ]}" (.obj []) [("/a", "x")] = .error .undefinedVariable := by
  render_stageP [Natsuzora.Node.includeN "/a" [("v", ["nothing"])]] [("/a", Except.ok [Natsuzora.Node.text "x"])]

/-- undefined variable inside a partial -/
example : render "{[!include /a ]}" (.obj []) [("/a", "{[ nothing ]}")] = .error .undefinedVariable := by
  render_stageP [Natsuzora.Node.includeN "/a" []] [("/a", Except.ok [Natsuzora.Node.var ["nothing"] (Natsuzora.Modifier.none)])]

/-- partial cannot see the arguments of another include -/
example : render "{[!include /a v=x ]}{[ v ]}" (.obj [("x", .str "X")]) [("/a", "{[ v ]}")] = .error .undefinedVariable := by
  render_stageP [Natsuzora.Node.includeN "/a" [("v", ["x"])], Natsuzora.Node.var ["v"] (Natsuzora.Modifier.none)] [("/a", Except.ok [Natsuzora.Node.var ["v"] (Natsuzora.Modifier.none)])]

/-- partial sees the each variable of the caller -/
example : render "{[#each xs as v]}{[!include /a ]}{[/each]}" (.obj [("xs", .arr [.str "1", .str "2"])]) [("/a", "<{[ v ]}>")] = .ok "<1><2>" := by
  render_stageP [Natsuzora.Node.eachN ["xs"] "v" [Natsuzora.Node.includeN "/a" []]] [("/a", Except.ok [Natsuzora.Node.text "<", Natsuzora.Node.var ["v"] (Natsuzora.Modifier.none), Natsuzora.Node.text ">"])]

/-- each variable in a partial cannot shadow the caller's each variable -/
example : render "{[#each xs as v]}{[!include /a ]}{[/each]}" (.obj [("xs", .arr [.str "1"])]) [("/a", "{[#each xs as v]}{[/each]}")] = .error .shadowing := by
  render_stageP [Natsuzora.Node.eachN ["xs"] "v" [Natsuzora.Node.includeN "/a" []]] [("/a", Except.ok [Natsuzora.Node.eachN ["xs"] "v" []])]

/-- each variable in a partial cannot shadow an argument -/
example : render "{[!include /a v=x ]}" (.obj [("x", .str "X"), ("xs", .arr [.str "1"])]) [("/a", "{[#each xs as v]}{[/each]}")] = .error .shadowing := by
  render_stageP [Natsuzora.Node.includeN "/a" [("v", ["x"])]] [("/a", Except.ok [Natsuzora.Node.eachN ["xs"] "v" []])]

/-- type error inside a partial -/
example : render "{[!include /a ]}" (.obj [("flag", .bool true)]) [("/a", "{[ flag ]}")] = .error .type := by
  render_stageP [Natsuzora.Node.includeN "/a" []] [("/a", Except.ok [Natsuzora.Node.var ["flag"] (Natsuzora.Modifier.none)])]

/-- duplicate include arguments are a syntax error -/
example : render "{[!include /a v=x v=x ]}" (.obj [("x", .str "X")]) [("/a", "{[ v ]}")] = .error .parse := by
  render_stage_fail

/-- include name segment cannot start with underscore -/
example : render "{[!include /_a ]}" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- include name must start with a slash -/
example : render "{[!include a ]}" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- include name cannot be a lone slash -/
example : render "{[!include / ]}" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- include name cannot end with a slash -/
example : render "{[!include /a/ ]}" (.obj []) [("/a", "x")] = .error .parse := by
  render_stage_fail

/-- include name cannot contain a dot -/
example : render "{[!include /a.b ]}" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- include argument value cannot be a literal -/
example : render "{[!include /a v=1 ]}" (.obj []) [("/a", "x")] = .error .parse := by
  render_stage_fail

/-- main template syntax error wins over an include error -/
example : render "{[!include /missing ]}{[#if x]}" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- an error in the main template before the include wins -/
example : render "{[ nothing ]}{[!include /missing ]}" (.obj []) [] = .error .undefinedVariable := by
  render_stage [Natsuzora.Node.var ["nothing"] (Natsuzora.Modifier.none), Natsuzora.Node.includeN "/missing" []]

/-- partial with trim markers -/
example : render "a {[!include /a ]} b" (.obj [("x", .str "X")]) [("/a", "  {[- x -]}  ")] = .ok "a X b" := by
  render_stageP [Natsuzora.Node.text "a ", Natsuzora.Node.includeN "/a" [], Natsuzora.Node.text " b"] [("/a", Except.ok [Natsuzora.Node.text "", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none)])]

/-- include name segment may be the reserved word if -/
example : render "{[!include /if ]}" (.obj []) [("/if", "x")] = .ok "x" := by
  render_stageP [Natsuzora.Node.includeN "/if" []] [("/if", Except.ok [Natsuzora.Node.text "x"])]

/-- include name segment may be the reserved word unless -/
example : render "{[!include /unless ]}" (.obj []) [("/unless", "x")] = .ok "x" := by
  render_stageP [Natsuzora.Node.includeN "/unless" []] [("/unless", Except.ok [Natsuzora.Node.text "x"])]

/-- include name segment may be the reserved word else -/
example : render "{[!include /else ]}" (.obj []) [("/else", "x")] = .ok "x" := by
  render_stageP [Natsuzora.Node.includeN "/else" []] [("/else", Except.ok [Natsuzora.Node.text "x"])]

/-- include name segment may be the reserved word each -/
example : render "{[!include /each ]}" (.obj []) [("/each", "x")] = .ok "x" := by
  render_stageP [Natsuzora.Node.includeN "/each" []] [("/each", Except.ok [Natsuzora.Node.text "x"])]

/-- include name segment may be the reserved word as -/
example : render "{[!include /as ]}" (.obj []) [("/as", "x")] = .ok "x" := by
  render_stageP [Natsuzora.Node.includeN "/as" []] [("/as", Except.ok [Natsuzora.Node.text "x"])]

/-- include name segment may be the reserved word in -/
example : render "{[!include /in ]}" (.obj []) [("/in", "x")] = .ok "x" := by
  render_stageP [Natsuzora.Node.includeN "/in" []] [("/in", Except.ok [Natsuzora.Node.text "x"])]

/-- include name segment may be the reserved word of -/
example : render "{[!include /of ]}" (.obj []) [("/of", "x")] = .ok "x" := by
  render_stageP [Natsuzora.Node.includeN "/of" []] [("/of", Except.ok [Natsuzora.Node.text "x"])]

/-- include name segment may be the reserved word unsecure -/
example : render "{[!include /unsecure ]}" (.obj []) [("/unsecure", "x")] = .ok "x" := by
  render_stageP [Natsuzora.Node.includeN "/unsecure" []] [("/unsecure", Except.ok [Natsuzora.Node.text "x"])]

/-- include name segment may be the reserved word true -/
example : render "{[!include /true ]}" (.obj []) [("/true", "x")] = .ok "x" := by
  render_stageP [Natsuzora.Node.includeN "/true" []] [("/true", Except.ok [Natsuzora.Node.text "x"])]

/-- include name segment may be the reserved word false -/
example : render "{[!include /false ]}" (.obj []) [("/false", "x")] = .ok "x" := by
  render_stageP [Natsuzora.Node.includeN "/false" []] [("/false", Except.ok [Natsuzora.Node.text "x"])]

/-- include name segment may be the reserved word null -/
example : render "{[!include /null ]}" (.obj []) [("/null", "x")] = .ok "x" := by
  render_stageP [Natsuzora.Node.includeN "/null" []] [("/null", Except.ok [Natsuzora.Node.text "x"])]

/-- include name segment may be the reserved word include -/
example : render "{[!include /include ]}" (.obj []) [("/include", "x")] = .ok "x" := by
  render_stageP [Natsuzora.Node.includeN "/include" []] [("/include", Except.ok [Natsuzora.Node.text "x"])]

/-- include name segment may be a reserved word in a nested name -/
example : render "{[!include /a/null ]}" (.obj []) [("/a/null", "x")] = .ok "x" := by
  render_stageP [Natsuzora.Node.includeN "/a/null" []] [("/a/null", Except.ok [Natsuzora.Node.text "x"])]

/-- include name segment may be a reserved word in the middle -/
example : render "{[!include /layout/each/item ]}" (.obj []) [("/layout/each/item", "x")] = .ok "x" := by
  render_stageP [Natsuzora.Node.includeN "/layout/each/item" []] [("/layout/each/item", Except.ok [Natsuzora.Node.text "x"])]

/-- include argument name cannot be a reserved word -/
example : render "{[!include /a if=x ]}" (.obj [("x", .str "1")]) [("/a", "x")] = .error .parse := by
  render_stage_fail

/-- include name segment cannot start with underscore -/
example : render "{[!include /_a ]}" (.obj []) [("/_a", "x")] = .error .parse := by
  render_stage_fail

/-- include name segment may contain a reserved word as a prefix -/
example : render "{[!include /include_card ]}" (.obj []) [("/include_card", "x")] = .ok "x" := by
  render_stageP [Natsuzora.Node.includeN "/include_card" []] [("/include_card", Except.ok [Natsuzora.Node.text "x"])]

/-- include argument wins over the caller's each variable -/
example : render "{[#each xs as item]}{[!include /p item=other ]}{[/each]}" (.obj [("xs", .arr [.str "a"]), ("other", .str "B")]) [("/p", "{[ item ]}")] = .ok "B" := by
  render_stageP [Natsuzora.Node.eachN ["xs"] "item" [Natsuzora.Node.includeN "/p" [("item", ["other"])]]] [("/p", Except.ok [Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none)])]

/-- include name without a leading slash is a syntax error -/
example : render "{[!include a/b ]}" (.obj []) [("/a/b", "x")] = .error .parse := by
  render_stage_fail

/-- include arguments are evaluated from the left -/
example : render "{[!include /p a=nope b=s.t ]}" (.obj [("s", .str "str")]) [("/p", "x")] = .error .undefinedVariable := by
  render_stageP [Natsuzora.Node.includeN "/p" [("a", ["nope"]), ("b", ["s", "t"])]] [("/p", Except.ok [Natsuzora.Node.text "x"])]

end Natsuzora
