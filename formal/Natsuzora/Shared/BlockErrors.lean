import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `tests/block_errors.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- unclosed if block -/
example : render "{[#if x]}hello" (.obj [("x", .bool true)]) [] = .error .parse := by
  render_stage_fail

/-- unclosed unless block -/
example : render "{[#unless x]}hello" (.obj [("x", .bool false)]) [] = .error .parse := by
  render_stage_fail

/-- unclosed each block -/
example : render "{[#each items as item]}{[ item ]}" (.obj [("items", .arr [.str "a"])]) [] = .error .parse := by
  render_stage_fail

/-- if closed with /each -/
example : render "{[#if x]}hello{[/each]}" (.obj [("x", .bool true)]) [] = .error .parse := by
  render_stage_fail

/-- if closed with /unless -/
example : render "{[#if x]}hello{[/unless]}" (.obj [("x", .bool true)]) [] = .error .parse := by
  render_stage_fail

/-- each closed with /if -/
example : render "{[#each items as item]}{[ item ]}{[/if]}" (.obj [("items", .arr [.str "a"])]) [] = .error .parse := by
  render_stage_fail

/-- unless closed with /if -/
example : render "{[#unless x]}hello{[/if]}" (.obj [("x", .bool false)]) [] = .error .parse := by
  render_stage_fail

/-- else without if -/
example : render "{[#else]}hello{[/if]}" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- extra close tag at top level -/
example : render "{[/if]}" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- unclosed tag delimiter -/
example : render "{[ name" (.obj [("name", .str "test")]) [] = .error .parse := by
  render_stage_fail

/-- unclosed comment -/
example : render "{[% this comment never ends" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- empty tag -/
example : render "{[]}" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- hash without keyword -/
example : render "{[# ]}" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- each without as -/
example : render "{[#each items]}{[/each]}" (.obj [("items", .arr [])]) [] = .error .parse := by
  render_stage_fail

/-- each without item name -/
example : render "{[#each items as]}{[/each]}" (.obj [("items", .arr [])]) [] = .error .parse := by
  render_stage_fail

/-- if without condition -/
example : render "{[#if]}{[/if]}" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- unless without condition -/
example : render "{[#unless]}{[/unless]}" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- whitespace before hash -/
example : render "{[ #if x]}hello{[/if]}" (.obj [("x", .bool true)]) [] = .error .parse := by
  render_stage_fail

/-- whitespace before slash -/
example : render "{[#if x]}hello{[ /if]}" (.obj [("x", .bool true)]) [] = .error .parse := by
  render_stage_fail

/-- whitespace before bang unsecure -/
example : render "{[ !unsecure x]}" (.obj [("x", .str "hello")]) [] = .error .parse := by
  render_stage_fail

/-- whitespace before bang include -/
example : render "{[ !include /test ]}" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- double dot in path -/
example : render "{[ a..b ]}" (.obj [("a", .obj [("b", .str "x")])]) [] = .error .parse := by
  render_stage_fail

/-- path starting with dot -/
example : render "{[ .name ]}" (.obj [("name", .str "test")]) [] = .error .parse := by
  render_stage_fail

/-- two else tags in one if block -/
example : render "{[#if x]}a{[#else]}b{[#else]}c{[/if]}" (.obj [("x", .bool true)]) [] = .error .parse := by
  render_stage_fail

/-- each with a word other than as -/
example : render "{[#each items using item]}{[/each]}" (.obj [("items", .arr [])]) [] = .error .parse := by
  render_stage_fail

end Natsuzora
