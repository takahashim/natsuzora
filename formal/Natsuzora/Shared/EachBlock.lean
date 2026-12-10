import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `tests/each_block.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- each with string array -/
example : render "{[#each items as item]}{[ item ]}{[/each]}" (.obj [("items", .arr [.str "a", .str "b", .str "c"])]) [] = .ok "abc" := by
  render_stage [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none)]]

/-- each with integer array -/
example : render "{[#each items as item]}{[ item ]}{[/each]}" (.obj [("items", .arr [.int (1), .int (2), .int (3)])]) [] = .ok "123" := by
  render_stage [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none)]]

/-- each with empty array -/
example : render "{[#each items as item]}{[ item ]}{[/each]}" (.obj [("items", .arr [])]) [] = .ok "" := by
  render_stage [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none)]]

/-- each with object items -/
example : render "{[#each users as user]}{[ user.name ]}{[/each]}" (.obj [("users", .arr [.obj [("name", .str "Alice")], .obj [("name", .str "Bob")]])]) [] = .ok "AliceBob" := by
  render_stage [Natsuzora.Node.eachN ["users"] "user" [Natsuzora.Node.var ["user", "name"] (Natsuzora.Modifier.none)]]

/-- each with nested path -/
example : render "{[#each data.items as item]}{[ item ]}{[/each]}" (.obj [("data", .obj [("items", .arr [.str "x", .str "y"])])]) [] = .ok "xy" := by
  render_stage [Natsuzora.Node.eachN ["data", "items"] "item" [Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none)]]

/-- each with surrounding text -/
example : render "Before{[#each items as item]}[{[ item ]}]{[/each]}After" (.obj [("items", .arr [.str "a", .str "b"])]) [] = .ok "Before[a][b]After" := by
  render_stage [Natsuzora.Node.text "Before", Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.text "[", Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none), Natsuzora.Node.text "]"], Natsuzora.Node.text "After"]

/-- nested each blocks -/
example : render "{[#each rows as row]}{[#each row as cell]}{[ cell ]}{[/each]},{[/each]}" (.obj [("rows", .arr [.arr [.str "a", .str "b"], .arr [.str "c", .str "d"]])]) [] = .ok "ab,cd," := by
  render_stage [Natsuzora.Node.eachN ["rows"] "row" [Natsuzora.Node.eachN ["row"] "cell" [Natsuzora.Node.var ["cell"] (Natsuzora.Modifier.none)], Natsuzora.Node.text ","]]

/-- each with if inside -/
example : render "{[#each items as item]}{[#if item.active]}{[ item.name ]}{[/if]}{[/each]}" (.obj [("items", .arr [.obj [("name", .str "A"), ("active", .bool true)], .obj [("name", .str "B"), ("active", .bool false)], .obj [("name", .str "C"), ("active", .bool true)]])]) [] = .ok "AC" := by
  render_stage [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.ifN ["item", "active"] [Natsuzora.Node.var ["item", "name"] (Natsuzora.Modifier.none)] none]]

/-- if with each inside -/
example : render "{[#if show]}{[#each items as item]}{[ item ]}{[/each]}{[/if]}" (.obj [("show", .bool true), ("items", .arr [.str "a", .str "b"])]) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.ifN ["show"] [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none)]] none]

/-- each with single item -/
example : render "{[#each items as item]}{[ item ]}{[/each]}" (.obj [("items", .arr [.str "only"])]) [] = .ok "only" := by
  render_stage [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.var ["item"] (Natsuzora.Modifier.none)]]

/-- each with null items in array using nullable modifier -/
example : render "{[#each items as item]}[{[ item? ]}]{[/each]}" (.obj [("items", .arr [.str "a", .null, .str "b"])]) [] = .ok "[a][][b]" := by
  render_stage [Natsuzora.Node.eachN ["items"] "item" [Natsuzora.Node.text "[", Natsuzora.Node.var ["item"] (Natsuzora.Modifier.nullable), Natsuzora.Node.text "]"]]

end Natsuzora
