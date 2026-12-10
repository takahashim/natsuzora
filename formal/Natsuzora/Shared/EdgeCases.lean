import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `tests/edge_cases.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- empty template -/
example : render "" (.obj []) [] = .ok "" := by
  render_stage []

/-- whitespace only template -/
example : render "   " (.obj []) [] = .ok "   " := by
  render_stage [Natsuzora.Node.text "   "]

/-- newline only template -/
example : render "\n" (.obj []) [] = .ok "\n" := by
  render_stage [Natsuzora.Node.text "\n"]

/-- empty if body true -/
example : render "a{[#if x]}{[/if]}b" (.obj [("x", .bool true)]) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.ifN ["x"] [] none, Natsuzora.Node.text "b"]

/-- empty if body false -/
example : render "a{[#if x]}{[/if]}b" (.obj [("x", .bool false)]) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.ifN ["x"] [] none, Natsuzora.Node.text "b"]

/-- empty else body -/
example : render "a{[#if x]}yes{[#else]}{[/if]}b" (.obj [("x", .bool false)]) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.ifN ["x"] [Natsuzora.Node.text "yes"] (some []), Natsuzora.Node.text "b"]

/-- empty each body -/
example : render "a{[#each items as item]}{[/each]}b" (.obj [("items", .arr [.str "x", .str "y"])]) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.eachN ["items"] "item" [], Natsuzora.Node.text "b"]

/-- empty unless body -/
example : render "a{[#unless x]}{[/unless]}b" (.obj [("x", .bool false)]) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.unlessN ["x"] [], Natsuzora.Node.text "b"]

/-- consecutive variables no space -/
example : render "{[ a ]}{[ b ]}{[ c ]}" (.obj [("a", .str "X"), ("b", .str "Y"), ("c", .str "Z")]) [] = .ok "XYZ" := by
  render_stage [Natsuzora.Node.var ["a"] (Natsuzora.Modifier.none), Natsuzora.Node.var ["b"] (Natsuzora.Modifier.none), Natsuzora.Node.var ["c"] (Natsuzora.Modifier.none)]

/-- consecutive tags with text -/
example : render "{[ a ]}-{[ b ]}-{[ c ]}" (.obj [("a", .str "1"), ("b", .str "2"), ("c", .str "3")]) [] = .ok "1-2-3" := by
  render_stage [Natsuzora.Node.var ["a"] (Natsuzora.Modifier.none), Natsuzora.Node.text "-", Natsuzora.Node.var ["b"] (Natsuzora.Modifier.none), Natsuzora.Node.text "-", Natsuzora.Node.var ["c"] (Natsuzora.Modifier.none)]

/-- variable with minimal whitespace -/
example : render "{[name]}" (.obj [("name", .str "test")]) [] = .ok "test" := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none)]

/-- variable with extra whitespace -/
example : render "{[   name   ]}" (.obj [("name", .str "test")]) [] = .ok "test" := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none)]

/-- deeply nested if blocks -/
example : render "{[#if a]}{[#if b]}{[#if c]}deep{[/if]}{[/if]}{[/if]}" (.obj [("a", .bool true), ("b", .bool true), ("c", .bool true)]) [] = .ok "deep" := by
  render_stage [Natsuzora.Node.ifN ["a"] [Natsuzora.Node.ifN ["b"] [Natsuzora.Node.ifN ["c"] [Natsuzora.Node.text "deep"] none] none] none]

/-- deeply nested if blocks middle false -/
example : render "{[#if a]}{[#if b]}{[#if c]}deep{[/if]}{[/if]}{[/if]}" (.obj [("a", .bool true), ("b", .bool false), ("c", .bool true)]) [] = .ok "" := by
  render_stage [Natsuzora.Node.ifN ["a"] [Natsuzora.Node.ifN ["b"] [Natsuzora.Node.ifN ["c"] [Natsuzora.Node.text "deep"] none] none] none]

/-- each with single item -/
example : render "{[#each items as item]}{[ item ]}{[/each]}" (.obj [("items", .arr [.str "only"])]) [] = .ok "only" := by
  render_stage [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none)]]

/-- each with empty array -/
example : render "before{[#each items as item]}{[ item ]}{[/each]}after" (.obj [("items", .arr [])]) [] = .ok "beforeafter" := by
  render_stage [Natsuzora.Node.text "before", Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none)], Natsuzora.Node.text "after"]

/-- nested each blocks -/
example : render "{[#each rows as row]}{[#each row.cells as cell]}{[ cell ]}{[/each]}|{[/each]}" (.obj [("rows", .arr [.obj [("cells", .arr [.str "a", .str "b"])], .obj [("cells", .arr [.str "c", .str "d"])]])]) [] = .ok "ab|cd|" := by
  render_stage [Natsuzora.Node.eachN ["rows"] "row" [Natsuzora.Node.eachN ["row", "cells"] "cell" [Natsuzora.Node.var ["cell"] (Natsuzora.Modifier.none)], Natsuzora.Node.text "|"]]

/-- if inside each with else -/
example : render "{[#each items as item]}{[#if item.ok]}Y{[#else]}N{[/if]}{[/each]}" (.obj [("items", .arr [.obj [("ok", .bool true)], .obj [("ok", .bool false)], .obj [("ok", .bool true)]])]) [] = .ok "YNY" := by
  render_stage [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.ifN ["item", "ok"] [Natsuzora.Node.text "Y"] (some [Natsuzora.Node.text "N"])]]

/-- multiple blocks in sequence -/
example : render "{[#if a]}A{[/if]}{[#if b]}B{[/if]}{[#if c]}C{[/if]}" (.obj [("a", .bool true), ("b", .bool false), ("c", .bool true)]) [] = .ok "AC" := by
  render_stage [Natsuzora.Node.ifN ["a"] [Natsuzora.Node.text "A"] none, Natsuzora.Node.ifN ["b"] [Natsuzora.Node.text "B"] none, Natsuzora.Node.ifN ["c"] [Natsuzora.Node.text "C"] none]

/-- text with special characters no escaping needed -/
example : render "Hello & welcome to <world>" (.obj []) [] = .ok "Hello & welcome to <world>" := by
  render_stage [Natsuzora.Node.text "Hello & welcome to <world>"]

/-- multiline text preserved -/
example : render "line1\nline2\nline3" (.obj []) [] = .ok "line1\nline2\nline3" := by
  render_stage [Natsuzora.Node.text "line1\nline2\nline3"]

/-- tab characters in text -/
example : render "col1\tcol2\tcol3" (.obj []) [] = .ok "col1\tcol2\tcol3" := by
  render_stage [Natsuzora.Node.text "col1\tcol2\tcol3"]

/-- comment between text -/
example : render "hello{[% comment ]}world" (.obj []) [] = .ok "helloworld" := by
  render_stage [Natsuzora.Node.text "hello", Natsuzora.Node.text "world"]

/-- multiple comments -/
example : render "a{[% x ]}b{[% y ]}c" (.obj []) [] = .ok "abc" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.text "b", Natsuzora.Node.text "c"]

/-- comment inside if block -/
example : render "{[#if x]}{[% hidden ]}visible{[/if]}" (.obj [("x", .bool true)]) [] = .ok "visible" := by
  render_stage [Natsuzora.Node.ifN ["x"] [Natsuzora.Node.text "visible"] none]

/-- variable containing html entities -/
example : render "{[ content ]}" (.obj [("content", .str "<div class=\"test\">&amp;</div>")]) [] = .ok "&lt;div class=&quot;test&quot;&gt;&amp;amp;&lt;/div&gt;" := by
  render_stage [Natsuzora.Node.var ["content"] (Natsuzora.Modifier.none)]

/-- unsecure with html content -/
example : render "{[!unsecure content ]}" (.obj [("content", .str "<b>bold</b>")]) [] = .ok "<b>bold</b>" := by
  render_stage [Natsuzora.Node.unsecure ["content"]]

/-- deep path access -/
example : render "{[ a.b.c.d.e ]}" (.obj [("a", .obj [("b", .obj [("c", .obj [("d", .obj [("e", .str "deep")])])])])]) [] = .ok "deep" := by
  render_stage [Natsuzora.Node.var ["a", "b", "c", "d", "e"] (Natsuzora.Modifier.none)]

/-- each then access outer variable -/
example : render "{[#each items as item]}{[ item ]}{[ sep ]}{[/each]}" (.obj [("items", .arr [.str "a", .str "b"]), ("sep", .str ",")]) [] = .ok "a,b," := by
  render_stage [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none), Natsuzora.Node.var ["sep"] (Natsuzora.Modifier.none)]]

/-- nullable in if body -/
example : render "{[#if show]}{[ value? ]}{[/if]}" (.obj [("show", .bool true), ("value", .null)]) [] = .ok "" := by
  render_stage [Natsuzora.Node.ifN ["show"] [Natsuzora.Node.var ["value"] (Natsuzora.Modifier.nullable)] none]

/-- required modifier with valid value -/
example : render "{[ name! ]}" (.obj [("name", .str "Alice")]) [] = .ok "Alice" := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.required)]

/-- shadowing error in each -/
example : render "{[#each items as items]}x{[/each]}" (.obj [("items", .arr [.str "a"])]) [] = .error .shadowing := by
  render_stage [Natsuzora.Node.eachN ["items"] "items" [Natsuzora.Node.text "x"]]

/-- shadowing error nested each -/
example : render "{[#each rows as row]}{[#each row.cells as row]}x{[/each]}{[/each]}" (.obj [("rows", .arr [.obj [("cells", .arr [.str "a"])]])]) [] = .error .shadowing := by
  render_stage [Natsuzora.Node.eachN ["rows"] "row" [Natsuzora.Node.eachN ["row", "cells"] "row" [Natsuzora.Node.text "x"]]]

end Natsuzora
