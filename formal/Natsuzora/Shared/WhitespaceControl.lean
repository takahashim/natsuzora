import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `tests/whitespace_control.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- variable trim before -/
example : render "line1\n  {[- name ]}" (.obj [("name", .str "A")]) [] = .ok "line1\nA" := by
  render_stage [Natsuzora.Node.text "line1\n", Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none)]

/-- variable trim after -/
example : render "{[ name -]}\nnext" (.obj [("name", .str "A")]) [] = .ok "Anext" := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none), Natsuzora.Node.text "next"]

/-- variable trim both -/
example : render "before\n  {[- name -]}\nafter" (.obj [("name", .str "A")]) [] = .ok "before\nAafter" := by
  render_stage [Natsuzora.Node.text "before\n", Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none), Natsuzora.Node.text "after"]

/-- variable left trim no-op when non-whitespace before tag -/
example : render "line  {[- name ]}" (.obj [("name", .str "A")]) [] = .ok "line  A" := by
  render_stage [Natsuzora.Node.text "line  ", Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none)]

/-- variable right trim no-op when non-whitespace on same line -/
example : render "{[ name -]}  next" (.obj [("name", .str "A")]) [] = .ok "A  next" := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none), Natsuzora.Node.text "  next"]

/-- if block trim open after -/
example : render "{[#if x -]}\nyes{[/if]}" (.obj [("x", .bool true)]) [] = .ok "yes" := by
  render_stage [Natsuzora.Node.ifN ["x"] [Natsuzora.Node.text "yes"] none]

/-- if block trim close before -/
example : render "{[#if x]}yes\n{[-/if]}" (.obj [("x", .bool true)]) [] = .ok "yes\n" := by
  render_stage [Natsuzora.Node.ifN ["x"] [Natsuzora.Node.text "yes\n"] none]

/-- if block trim both inner -/
example : render "{[#if x -]}\nyes\n{[-/if]}" (.obj [("x", .bool true)]) [] = .ok "yes\n" := by
  render_stage [Natsuzora.Node.ifN ["x"] [Natsuzora.Node.text "yes\n"] none]

/-- if block trim all -/
example : render "before\n{[-#if x -]}\nyes\n{[-/if -]}\nafter" (.obj [("x", .bool true)]) [] = .ok "before\nyes\nafter" := by
  render_stage [Natsuzora.Node.text "before\n", Natsuzora.Node.ifN ["x"] [Natsuzora.Node.text "yes\n"] none, Natsuzora.Node.text "after"]

/-- if block false trim all -/
example : render "before\n{[-#if x -]}\nyes\n{[-/if -]}\nafter" (.obj [("x", .bool false)]) [] = .ok "before\nafter" := by
  render_stage [Natsuzora.Node.text "before\n", Natsuzora.Node.ifN ["x"] [Natsuzora.Node.text "yes\n"] none, Natsuzora.Node.text "after"]

/-- if else trim all true -/
example : render "A\n{[-#if x -]}\nyes\n{[-#else -]}\nno\n{[-/if -]}\nB" (.obj [("x", .bool true)]) [] = .ok "A\nyes\nB" := by
  render_stage [Natsuzora.Node.text "A\n", Natsuzora.Node.ifN ["x"] [Natsuzora.Node.text "yes\n"] (some [Natsuzora.Node.text "no\n"]), Natsuzora.Node.text "B"]

/-- if else trim all false -/
example : render "A\n{[-#if x -]}\nyes\n{[-#else -]}\nno\n{[-/if -]}\nB" (.obj [("x", .bool false)]) [] = .ok "A\nno\nB" := by
  render_stage [Natsuzora.Node.text "A\n", Natsuzora.Node.ifN ["x"] [Natsuzora.Node.text "yes\n"] (some [Natsuzora.Node.text "no\n"]), Natsuzora.Node.text "B"]

/-- unless block trim all -/
example : render "before\n{[-#unless x -]}\nshown\n{[-/unless -]}\nafter" (.obj [("x", .bool false)]) [] = .ok "before\nshown\nafter" := by
  render_stage [Natsuzora.Node.text "before\n", Natsuzora.Node.unlessN ["x"] [Natsuzora.Node.text "shown\n"], Natsuzora.Node.text "after"]

/-- each block trim all -/
example : render "<ul>\n{[-#each items as item -]}\n<li>{[ item ]}</li>\n{[-/each -]}\n</ul>" (.obj [("items", .arr [.str "a", .str "b"])]) [] = .ok "<ul>\n<li>a</li>\n<li>b</li>\n</ul>" := by
  render_stage [Natsuzora.Node.text "<ul>\n", Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.text "<li>", Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</li>\n"], Natsuzora.Node.text "</ul>"]

/-- each block with indent cleanup -/
example : render "<ul>\n  {[-#each items as item -]}\n  <li>{[ item ]}</li>\n  {[-/each -]}\n</ul>" (.obj [("items", .arr [.str "a", .str "b"])]) [] = .ok "<ul>\n  <li>a</li>\n  <li>b</li>\n</ul>" := by
  render_stage [Natsuzora.Node.text "<ul>\n", Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.text "  <li>", Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none), Natsuzora.Node.text "</li>\n"], Natsuzora.Node.text "</ul>"]

/-- comment with whitespace control -/
example : render "before\n  {[-% comment -]}\nafter" (.obj []) [] = .ok "before\nafter" := by
  render_stage [Natsuzora.Node.text "before\n", Natsuzora.Node.text "after"]

/-- left trim skips a text emptied by a right trim -/
example : render "x\n  {[% c -]}  \n{[- y ]}" (.obj [("y", .str "Y")]) [] = .ok "x\nY" := by
  render_stage [Natsuzora.Node.text "x\n", Natsuzora.Node.var ["y"] (Natsuzora.Modifier.none)]

/-- left trim stops at a text emptied by a left trim -/
example : render "p\n  {[ x ]}  {[- y ]}{[- z ]}" (.obj [("x", .str "X"), ("y", .str "Y"), ("z", .str "Z")]) [] = .ok "p\n  XYZ" := by
  render_stage [Natsuzora.Node.text "p\n  ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "", Natsuzora.Node.var ["y"] (Natsuzora.Modifier.none), Natsuzora.Node.var ["z"] (Natsuzora.Modifier.none)]

/-- right trim removes CRLF as one line break -/
example : render "{[ name -]}\r\nnext" (.obj [("name", .str "A")]) [] = .ok "Anext" := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none), Natsuzora.Node.text "next"]

/-- right trim removes a lone CR -/
example : render "{[ name -]}\rnext" (.obj [("name", .str "A")]) [] = .ok "Anext" := by
  render_stage [Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none), Natsuzora.Node.text "next"]

/-- left trim treats a tab as indentation -/
example : render "line1\n\t{[- name ]}" (.obj [("name", .str "A")]) [] = .ok "line1\nA" := by
  render_stage [Natsuzora.Node.text "line1\n", Natsuzora.Node.var ["name"] (Natsuzora.Modifier.none)]

/-- a dash followed by a space before the close is an error -/
example : render "{[ a- ]}" (.obj [("a", .int (1))]) [] = .error .parse := by
  render_stage_fail

/-- two dashes after the tag open are an error -/
example : render "{[-- a ]}" (.obj [("a", .int (1))]) [] = .error .parse := by
  render_stage_fail

/-- a dash inside a tag is an error -/
example : render "{[ - a ]}" (.obj [("a", .int (1))]) [] = .error .parse := by
  render_stage_fail

/-- a lone dash between spaces is an error -/
example : render "{[ a - ]}" (.obj [("a", .int (1))]) [] = .error .parse := by
  render_stage_fail

/-- a dash inside a block tag is an error -/
example : render "{[#if a - b]}x{[/if]}" (.obj [("a", .int (1))]) [] = .error .parse := by
  render_stage_fail

end Natsuzora
