import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `tests/comment.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- comment is ignored -/
example : render "Hello{[% comment ]}World" (.obj []) [] = .ok "HelloWorld" := by
  render_stage [Natsuzora.Node.text "Hello", Natsuzora.Node.text "World"]

/-- comment with spaces around -/
example : render "Hello {[% comment ]} World" (.obj []) [] = .ok "Hello  World" := by
  render_stage [Natsuzora.Node.text "Hello ", Natsuzora.Node.text " World"]

/-- multi-line comment -/
example : render "Hello{[% this is\na multi-line\ncomment ]}World" (.obj []) [] = .ok "HelloWorld" := by
  render_stage [Natsuzora.Node.text "Hello", Natsuzora.Node.text "World"]

/-- comment between variables -/
example : render "{[ a ]}{[% ignored ]}{[ b ]}" (.obj [("a", .str "1"), ("b", .str "2")]) [] = .ok "12" := by
  render_stage [Natsuzora.Node.var ["a"] (Natsuzora.Modifier.none), Natsuzora.Node.var ["b"] (Natsuzora.Modifier.none)]

/-- comment inside if block -/
example : render "{[#if x]}{[% comment ]}yes{[/if]}" (.obj [("x", .bool true)]) [] = .ok "yes" := by
  render_stage [Natsuzora.Node.ifN ["x"] [Natsuzora.Node.text "yes"] none]

/-- comment with left trim -/
example : render "line1\n  {[-% comment ]}line2" (.obj []) [] = .ok "line1\nline2" := by
  render_stage [Natsuzora.Node.text "line1\n", Natsuzora.Node.text "line2"]

/-- comment with right trim -/
example : render "before{[% comment -]}\nafter" (.obj []) [] = .ok "beforeafter" := by
  render_stage [Natsuzora.Node.text "before", Natsuzora.Node.text "after"]

/-- comment with special characters -/
example : render "a{[% <div class=\"x\">, {y: (1,2)}. ]}b" (.obj []) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.text "b"]

/-- comment containing open delimiter -/
example : render "a{[% {[ not a tag ]}b" (.obj []) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.text "b"]

/-- comment with bracket inside content -/
example : render "a{[%x]y]}b" (.obj []) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.text "b"]

/-- comment content ending with bracket -/
example : render "a{[%x]]}b" (.obj []) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.text "b"]

/-- comment with specials and right trim -/
example : render "before{[% <b>&\"x\" -]}\nafter" (.obj []) [] = .ok "beforeafter" := by
  render_stage [Natsuzora.Node.text "before", Natsuzora.Node.text "after"]

/-- comment with specials and left trim -/
example : render "line1\n  {[-% <c> ]}line2" (.obj []) [] = .ok "line1\nline2" := by
  render_stage [Natsuzora.Node.text "line1\n", Natsuzora.Node.text "line2"]

/-- dash inside comment content -/
example : render "a{[% x-y ]}b" (.obj []) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.text "b"]

/-- dash then space is not a trim flag -/
example : render "a{[% x - ]}b" (.obj []) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.text "b"]

/-- empty comment with right trim -/
example : render "a{[%-]}\nb" (.obj []) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.text "b"]

/-- double dash comment is content dash plus trim -/
example : render "a{[%--]}\nb" (.obj []) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.text "b"]

/-- empty comment -/
example : render "a{[%]}b" (.obj []) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.text "b"]

/-- comment terminates at first close delimiter -/
example : render "a{[% c ]}b]}c" (.obj []) [] = .ok "ab]}c" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.text "b]}c"]

/-- multi-line comment with special characters -/
example : render "a{[% <x>\n{y}, :z ]}b" (.obj []) [] = .ok "ab" := by
  render_stage [Natsuzora.Node.text "a", Natsuzora.Node.text "b"]

/-- unclosed comment with special characters -/
example : render "{[% <unclosed" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- unclosed comment -/
example : render "{[% abc" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- space before percent is not a comment -/
example : render "{[ % c ]}" (.obj []) [] = .error .parse := by
  render_stage_fail

/-- percent in the middle of a tag -/
example : render "{[ a % b ]}" (.obj [("a", .str "1"), ("b", .str "2")]) [] = .error .parse := by
  render_stage_fail

/-- comment ends at the first close delimiter even when a brace follows -/
example : render "{[% x ]}}" (.obj []) [] = .ok "}" := by
  render_stage [Natsuzora.Node.text "}"]

end Natsuzora
