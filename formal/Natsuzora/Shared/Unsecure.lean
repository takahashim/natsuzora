import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `tests/unsecure.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- unsecure outputs raw html -/
example : render "{[!unsecure html ]}" (.obj [("html", .str "<b>bold</b>")]) [] = .ok "<b>bold</b>" := by
  render_stage [Natsuzora.Node.unsecure ["html"]]

/-- unsecure with script tag -/
example : render "{[!unsecure html ]}" (.obj [("html", .str "<script>alert('test')</script>")]) [] = .ok "<script>alert('test')</script>" := by
  render_stage [Natsuzora.Node.unsecure ["html"]]

/-- unsecure with ampersand -/
example : render "{[!unsecure value ]}" (.obj [("value", .str "a & b")]) [] = .ok "a & b" := by
  render_stage [Natsuzora.Node.unsecure ["value"]]

/-- unsecure with quotes -/
example : render "{[!unsecure value ]}" (.obj [("value", .str "\"quoted\" and 'single'")]) [] = .ok "\"quoted\" and 'single'" := by
  render_stage [Natsuzora.Node.unsecure ["value"]]

/-- unsecure with angle brackets -/
example : render "{[!unsecure value ]}" (.obj [("value", .str "<tag>content</tag>")]) [] = .ok "<tag>content</tag>" := by
  render_stage [Natsuzora.Node.unsecure ["value"]]

/-- escaped and unsecure side by side -/
example : render "{[ html ]}{[!unsecure html ]}{[ html ]}" (.obj [("html", .str "<b>")]) [] = .ok "&lt;b&gt;<b>&lt;b&gt;" := by
  render_stage [Natsuzora.Node.var ["html"] (Natsuzora.Modifier.none), Natsuzora.Node.unsecure ["html"], Natsuzora.Node.var ["html"] (Natsuzora.Modifier.none)]

/-- unsecure with dotted path -/
example : render "{[!unsecure user.html ]}" (.obj [("user", .obj [("html", .str "<em>emphasis</em>")])]) [] = .ok "<em>emphasis</em>" := by
  render_stage [Natsuzora.Node.unsecure ["user", "html"]]

/-- unsecure in if block -/
example : render "{[#if show]}{[!unsecure html ]}{[/if]}" (.obj [("show", .bool true), ("html", .str "<b>bold</b>")]) [] = .ok "<b>bold</b>" := by
  render_stage [Natsuzora.Node.ifN ["show"] [Natsuzora.Node.unsecure ["html"]] none]

/-- unsecure in each block -/
example : render "{[#each items as item]}{[!unsecure item ]}{[/each]}" (.obj [("items", .arr [.str "<a>", .str "<b>"])]) [] = .ok "<a><b>" := by
  render_stage [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.unsecure ["item"]]]

/-- unsecure with whitespace control before -/
example : render "line1\n  {[-!unsecure html ]}" (.obj [("html", .str "<b>")]) [] = .ok "line1\n<b>" := by
  render_stage [Natsuzora.Node.text "line1\n", Natsuzora.Node.unsecure ["html"]]

/-- unsecure with whitespace control after -/
example : render "{[!unsecure html -]}\nnext" (.obj [("html", .str "<b>")]) [] = .ok "<b>next" := by
  render_stage [Natsuzora.Node.unsecure ["html"], Natsuzora.Node.text "next"]

/-- unsecure with whitespace control both -/
example : render "before\n  {[-!unsecure html -]}\nafter" (.obj [("html", .str "<b>")]) [] = .ok "before\n<b>after" := by
  render_stage [Natsuzora.Node.text "before\n", Natsuzora.Node.unsecure ["html"], Natsuzora.Node.text "after"]

end Natsuzora
