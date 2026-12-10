import Lean.Data.Json
import Natsuzora

/-! 例の生成用：テンプレートの字句解析と構文解析の結果（`frontEnd`）を、Lean の項として書き出す。

標準入力の 1 行が 1 つのテンプレート（JSON の文字列）で、標準出力の 1 行が `some [...]` か `none`。
`--err` を付けると、パーシャルの解析結果（`frontErr`）を、`Except.ok [...]` か `Except.error ...` で書き出す。
生成スクリプト `gen_golden.rb` が、`RenderGolden.lean` の例に、節点の列を値として書き込むために使う。
コンパイル済みの実行ファイルなので、Lean に計算させる証明と違って、軽い。 -/

open Lean Natsuzora

partial def loop (err : Bool) (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  if line.trimAscii.isEmpty then loop err stdin stdout else
  let json ← IO.ofExcept (Json.parse line)
  let src ← IO.ofExcept (json.getStr?)
  let out := if err then (repr (frontErr src)).pretty 1000000 else (repr (frontEnd src)).pretty 1000000
  stdout.putStrLn out
  stdout.flush
  loop err stdin stdout

def main (args : List String) : IO Unit := do
  loop (args == ["--err"]) (← IO.getStdin) (← IO.getStdout)
