import Lean.Data.Json
import Natsuzora

/-! Lean ワーカー（`spec/formal.md`）。difftest のワーカープロトコル（JSONL）に答える。

JSON から `Value` への変換（`decode`）は入出力の層なので `partial` で書く。形式仕様の
定義（`Natsuzora/` の下）には `partial` を使わない。 -/

open Lean Natsuzora

/-- JSON の数値が整数を表すなら `int`、そうでなければ `float`。`3.0` は整数（§3.2）。 -/
def decodeNumber (n : JsonNumber) : Value :=
  let scale : Int := (10 : Int) ^ n.exponent
  if n.mantissa % scale == 0 then .int (n.mantissa / scale) else .float

partial def decode : Json → Value
  | .null => .null
  | .bool b => .bool b
  | .num n => decodeNumber n
  | .str s => .str s
  | .arr xs => .arr (xs.toList.map decode)
  | .obj kvs => .obj (kvs.toList.map fun (k, v) => (k, decode v))

def respond (id : Json) : Outcome → Json
  | .ok out => Json.mkObj [("id", id), ("ok", true), ("output", out)]
  | .error e => Json.mkObj [("id", id), ("ok", false), ("error", e.name)]
  | .unsupported => Json.mkObj [("id", id), ("unsupported", true)]

def handle (line : String) : IO Json := do
  let req ← IO.ofExcept (Json.parse line)
  let id := req.getObjValD "id"
  let template ← IO.ofExcept (req.getObjValAs? String "template")
  let data := decode (req.getObjValD "data")
  let partials := match req.getObjValD "partials" with
    | .obj kvs => kvs.toList.filterMap fun (k, v) => (v.getStr?.toOption.map fun s => (k, s))
    | _ => []
  return respond id (render template data partials)

partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  if line.trimAscii.isEmpty then loop stdin stdout else
  let json ← handle line
  stdout.putStrLn json.compress
  stdout.flush
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
