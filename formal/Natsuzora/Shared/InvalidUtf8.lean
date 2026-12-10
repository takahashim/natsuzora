import Natsuzora.RenderParsed
import Natsuzora.RenderBytes

/-! 自動生成：`gen_golden.rb` が `tests/invalid_utf8.json` から書き出す。手で直さない。

`render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
`render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

namespace Natsuzora

/-- invalid utf-8: lone continuation byte -/
example : renderBytes [0x61, 0x80, 0x62] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0x61, 0x80, 0x62] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: invalid start byte 0xFF -/
example : renderBytes [0x61, 0xFF, 0x62] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0x61, 0xFF, 0x62] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: invalid start byte 0xC0 -/
example : renderBytes [0xC0, 0x80] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0xC0, 0x80] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: invalid start byte 0xC1 -/
example : renderBytes [0xC1, 0xBF] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0xC1, 0xBF] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: invalid start byte 0xF5 -/
example : renderBytes [0xF5, 0x80, 0x80, 0x80] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0xF5, 0x80, 0x80, 0x80] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: overlong 3 bytes -/
example : renderBytes [0xE0, 0x80, 0x80] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0xE0, 0x80, 0x80] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: overlong 3 bytes slash -/
example : renderBytes [0xE0, 0x80, 0xAF] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0xE0, 0x80, 0xAF] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: overlong 4 bytes -/
example : renderBytes [0xF0, 0x80, 0x80, 0x80] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0xF0, 0x80, 0x80, 0x80] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: surrogate U+D800 -/
example : renderBytes [0xED, 0xA0, 0x80] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0xED, 0xA0, 0x80] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: surrogate U+DFFF -/
example : renderBytes [0xED, 0xBF, 0xBF] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0xED, 0xBF, 0xBF] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: above U+10FFFF -/
example : renderBytes [0xF4, 0x90, 0x80, 0x80] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0xF4, 0x90, 0x80, 0x80] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: truncated 2 bytes at end -/
example : renderBytes [0x61, 0xC3] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0x61, 0xC3] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: truncated 3 bytes at end -/
example : renderBytes [0x61, 0xE3, 0x81] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0x61, 0xE3, 0x81] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: truncated 4 bytes at end -/
example : renderBytes [0x61, 0xF0, 0x9F, 0x98] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0x61, 0xF0, 0x9F, 0x98] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: truncated followed by ascii -/
example : renderBytes [0xE3, 0x81, 0x41] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0xE3, 0x81, 0x41] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: invalid inside a tag -/
example : renderBytes [0x7B, 0x5B, 0x20, 0x78, 0x20, 0xFF, 0x20, 0x5D, 0x7D] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0x7B, 0x5B, 0x20, 0x78, 0x20, 0xFF, 0x20, 0x5D, 0x7D] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: invalid inside a comment -/
example : renderBytes [0x7B, 0x5B, 0x25, 0x20, 0xFF, 0x20, 0x5D, 0x7D] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0x7B, 0x5B, 0x25, 0x20, 0xFF, 0x20, 0x5D, 0x7D] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: invalid inside an unterminated tag -/
example : renderBytes [0x7B, 0x5B, 0x20, 0x78, 0x20, 0xFF] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0x7B, 0x5B, 0x20, 0x78, 0x20, 0xFF] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8: invalid after valid syntax error -/
example : renderBytes [0x7B, 0x5B, 0x20, 0x5D, 0x7D, 0xFF] (.obj []) [] = .error .parse := by
  have h : decodeUtf8 [0x7B, 0x5B, 0x20, 0x5D, 0x7D, 0xFF] = none := by decide
  exact renderBytes_none h _ _

/-- invalid utf-8 is reported before the data check -/
example : renderBytes [0xFF] (.arr []) [] = .error .parse := by
  have h : decodeUtf8 [0xFF] = none := by decide
  exact renderBytes_none h _ _

/-- valid utf-8: hiragana -/
example : renderBytes [0xE3, 0x81, 0x82] (.obj [("x", .str "A")]) [] = .ok "あ" := by
  have h1 : decodeUtf8 [0xE3, 0x81, 0x82] = some ("あ").toList := by decide
  have h2 : ([] : List (String × List Nat)).map (fun (k, b) => (k, partialSource b)) = [] := by decide
  rw [renderBytes_eval h1 h2]
  render_stage [Natsuzora.Node.text "あ"]

/-- valid utf-8: emoji (4 bytes) -/
example : renderBytes [0xF0, 0x9F, 0x98, 0x80] (.obj [("x", .str "A")]) [] = .ok "😀" := by
  have h1 : decodeUtf8 [0xF0, 0x9F, 0x98, 0x80] = some ("😀").toList := by decide
  have h2 : ([] : List (String × List Nat)).map (fun (k, b) => (k, partialSource b)) = [] := by decide
  rw [renderBytes_eval h1 h2]
  render_stage [Natsuzora.Node.text "😀"]

/-- valid utf-8: U+10FFFF -/
example : renderBytes [0xF4, 0x8F, 0xBF, 0xBF] (.obj [("x", .str "A")]) [] = .ok "􏿿" := by
  have h1 : decodeUtf8 [0xF4, 0x8F, 0xBF, 0xBF] = some ("􏿿").toList := by decide
  have h2 : ([] : List (String × List Nat)).map (fun (k, b) => (k, partialSource b)) = [] := by decide
  rw [renderBytes_eval h1 h2]
  render_stage [Natsuzora.Node.text "􏿿"]

/-- valid utf-8: U+D7FF just below surrogates -/
example : renderBytes [0xED, 0x9F, 0xBF] (.obj [("x", .str "A")]) [] = .ok "퟿" := by
  have h1 : decodeUtf8 [0xED, 0x9F, 0xBF] = some ("퟿").toList := by decide
  have h2 : ([] : List (String × List Nat)).map (fun (k, b) => (k, partialSource b)) = [] := by decide
  rw [renderBytes_eval h1 h2]
  render_stage [Natsuzora.Node.text "퟿"]

/-- valid utf-8: U+E000 just above surrogates -/
example : renderBytes [0xEE, 0x80, 0x80] (.obj [("x", .str "A")]) [] = .ok "" := by
  have h1 : decodeUtf8 [0xEE, 0x80, 0x80] = some ("").toList := by decide
  have h2 : ([] : List (String × List Nat)).map (fun (k, b) => (k, partialSource b)) = [] := by decide
  rw [renderBytes_eval h1 h2]
  render_stage [Natsuzora.Node.text ""]

/-- valid utf-8: U+0080 shortest 2 bytes -/
example : renderBytes [0xC2, 0x80] (.obj [("x", .str "A")]) [] = .ok "" := by
  have h1 : decodeUtf8 [0xC2, 0x80] = some ("").toList := by decide
  have h2 : ([] : List (String × List Nat)).map (fun (k, b) => (k, partialSource b)) = [] := by decide
  rw [renderBytes_eval h1 h2]
  render_stage [Natsuzora.Node.text ""]

/-- valid utf-8: U+0800 shortest 3 bytes -/
example : renderBytes [0xE0, 0xA0, 0x80] (.obj [("x", .str "A")]) [] = .ok "ࠀ" := by
  have h1 : decodeUtf8 [0xE0, 0xA0, 0x80] = some ("ࠀ").toList := by decide
  have h2 : ([] : List (String × List Nat)).map (fun (k, b) => (k, partialSource b)) = [] := by decide
  rw [renderBytes_eval h1 h2]
  render_stage [Natsuzora.Node.text "ࠀ"]

/-- valid utf-8: U+10000 shortest 4 bytes -/
example : renderBytes [0xF0, 0x90, 0x80, 0x80] (.obj [("x", .str "A")]) [] = .ok "𐀀" := by
  have h1 : decodeUtf8 [0xF0, 0x90, 0x80, 0x80] = some ("𐀀").toList := by decide
  have h2 : ([] : List (String × List Nat)).map (fun (k, b) => (k, partialSource b)) = [] := by decide
  rw [renderBytes_eval h1 h2]
  render_stage [Natsuzora.Node.text "𐀀"]

/-- valid utf-8: BOM is kept as a character -/
example : renderBytes [0xEF, 0xBB, 0xBF, 0x61] (.obj [("x", .str "A")]) [] = .ok "﻿a" := by
  have h1 : decodeUtf8 [0xEF, 0xBB, 0xBF, 0x61] = some ("﻿a").toList := by decide
  have h2 : ([] : List (String × List Nat)).map (fun (k, b) => (k, partialSource b)) = [] := by decide
  rw [renderBytes_eval h1 h2]
  render_stage [Natsuzora.Node.text "﻿a"]

/-- valid utf-8: valid multibyte next to a tag -/
example : renderBytes [0xE3, 0x81, 0x82, 0x7B, 0x5B, 0x20, 0x78, 0x20, 0x5D, 0x7D, 0xE3, 0x81, 0x84] (.obj [("x", .str "A")]) [] = .ok "あAい" := by
  have h1 : decodeUtf8 [0xE3, 0x81, 0x82, 0x7B, 0x5B, 0x20, 0x78, 0x20, 0x5D, 0x7D, 0xE3, 0x81, 0x84] = some ("あ{[ x ]}い").toList := by decide
  have h2 : ([] : List (String × List Nat)).map (fun (k, b) => (k, partialSource b)) = [] := by decide
  rw [renderBytes_eval h1 h2]
  render_stage [Natsuzora.Node.text "あ", Natsuzora.Node.var ["x"] (Natsuzora.Modifier.none), Natsuzora.Node.text "い"]

/-- invalid partial is a syntax error -/
example : renderBytes [0x7B, 0x5B, 0x21, 0x69, 0x6E, 0x63, 0x6C, 0x75, 0x64, 0x65, 0x20, 0x2F, 0x70, 0x5D, 0x7D] (.obj []) [("/p", [0x61, 0xFF, 0x62])] = .error .parse := by
  have h1 : decodeUtf8 [0x7B, 0x5B, 0x21, 0x69, 0x6E, 0x63, 0x6C, 0x75, 0x64, 0x65, 0x20, 0x2F, 0x70, 0x5D, 0x7D] = some ("{[!include /p]}").toList := by decide
  have h2 : ([("/p", [0x61, 0xFF, 0x62])] : List (String × List Nat)).map (fun (k, b) => (k, partialSource b)) = [("/p", "{[")] := by decide
  rw [renderBytes_eval h1 h2]
  render_stageP [Natsuzora.Node.includeN "/p" []] [("/p", Except.error (Natsuzora.Error.parse))]

/-- invalid partial after valid text is a syntax error -/
example : renderBytes [0x6F, 0x6B, 0x7B, 0x5B, 0x21, 0x69, 0x6E, 0x63, 0x6C, 0x75, 0x64, 0x65, 0x20, 0x2F, 0x70, 0x5D, 0x7D] (.obj []) [("/p", [0xED, 0xA0, 0x80])] = .error .parse := by
  have h1 : decodeUtf8 [0x6F, 0x6B, 0x7B, 0x5B, 0x21, 0x69, 0x6E, 0x63, 0x6C, 0x75, 0x64, 0x65, 0x20, 0x2F, 0x70, 0x5D, 0x7D] = some ("ok{[!include /p]}").toList := by decide
  have h2 : ([("/p", [0xED, 0xA0, 0x80])] : List (String × List Nat)).map (fun (k, b) => (k, partialSource b)) = [("/p", "{[")] := by decide
  rw [renderBytes_eval h1 h2]
  render_stageP [Natsuzora.Node.text "ok", Natsuzora.Node.includeN "/p" []] [("/p", Except.error (Natsuzora.Error.parse))]

/-- invalid partial in a branch that is not evaluated is not an error -/
example : renderBytes [0x7B, 0x5B, 0x23, 0x69, 0x66, 0x20, 0x66, 0x5D, 0x7D, 0x7B, 0x5B, 0x21, 0x69, 0x6E, 0x63, 0x6C, 0x75, 0x64, 0x65, 0x20, 0x2F, 0x70, 0x5D, 0x7D, 0x7B, 0x5B, 0x2F, 0x69, 0x66, 0x5D, 0x7D, 0x78] (.obj [("f", .bool false)]) [("/p", [0xFF])] = .ok "x" := by
  have h1 : decodeUtf8 [0x7B, 0x5B, 0x23, 0x69, 0x66, 0x20, 0x66, 0x5D, 0x7D, 0x7B, 0x5B, 0x21, 0x69, 0x6E, 0x63, 0x6C, 0x75, 0x64, 0x65, 0x20, 0x2F, 0x70, 0x5D, 0x7D, 0x7B, 0x5B, 0x2F, 0x69, 0x66, 0x5D, 0x7D, 0x78] = some ("{[#if f]}{[!include /p]}{[/if]}x").toList := by decide
  have h2 : ([("/p", [0xFF])] : List (String × List Nat)).map (fun (k, b) => (k, partialSource b)) = [("/p", "{[")] := by decide
  rw [renderBytes_eval h1 h2]
  render_stageP [Natsuzora.Node.ifN ["f"] [Natsuzora.Node.includeN "/p" []] none, Natsuzora.Node.text "x"] [("/p", Except.error (Natsuzora.Error.parse))]

/-- valid multibyte partial -/
example : renderBytes [0x7B, 0x5B, 0x21, 0x69, 0x6E, 0x63, 0x6C, 0x75, 0x64, 0x65, 0x20, 0x2F, 0x70, 0x5D, 0x7D] (.obj []) [("/p", [0xE3, 0x81, 0x82])] = .ok "あ" := by
  have h1 : decodeUtf8 [0x7B, 0x5B, 0x21, 0x69, 0x6E, 0x63, 0x6C, 0x75, 0x64, 0x65, 0x20, 0x2F, 0x70, 0x5D, 0x7D] = some ("{[!include /p]}").toList := by decide
  have h2 : ([("/p", [0xE3, 0x81, 0x82])] : List (String × List Nat)).map (fun (k, b) => (k, partialSource b)) = [("/p", "あ")] := by decide
  rw [renderBytes_eval h1 h2]
  render_stageP [Natsuzora.Node.includeN "/p" []] [("/p", Except.ok [Natsuzora.Node.text "あ"])]

end Natsuzora
