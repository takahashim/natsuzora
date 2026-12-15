import Lean.Data.Json
import Natsuzora.Run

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

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- 16 進の文字列（2 桁ずつ）をバイトの列にする。 -/
def fromHex (s : String) : Option (List Nat) :=
  let rec go : List Char → Option (List Nat)
    | [] => some []
    | a :: b :: r => do pure (((← hexVal a) * 16 + (← hexVal b)) :: (← go r))
    | _ => none
  go s.toList

def jsonNames (j : Json) (k : String) : List String := match j.getObjValD k with
  | .arr a => a.toList.filterMap fun v => v.getStr?.toOption
  | _ => []

def jsonPairs (j : Json) (k : String) : List (String × String) := match j.getObjValD k with
  | .arr a => a.toList.filterMap fun v => match v with
    | .arr #[.str e, .str n] => some (e, n)
    | _ => none
  | _ => []

/-- 要求の `forbid` と `allow`（`tests/README.md`）から、利用者の指定を作る。なければ指定なし。 -/
def decodePolicy (forbid allow : Json) : Policy :=
  ⟨(jsonNames forbid "attrs").map String.toList, (jsonNames forbid "prefixes").map String.toList,
    (jsonNames allow "data").map String.toList⟩

def handle (line : String) : IO Json := do
  let req ← IO.ofExcept (Json.parse line)
  let id := req.getObjValD "id"
  let data := decode (req.getObjValD "data")
  let P := decodePolicy (req.getObjValD "forbid") (req.getObjValD "allow")
  let strs (name : String) : List (String × String) := match req.getObjValD name with
    | .obj kvs => kvs.toList.filterMap fun (k, v) => (v.getStr?.toOption.map fun s => (k, s))
    | _ => []
  let hexTemplate := (req.getObjValAs? String "template_hex").toOption
  let hexPartials := strs "partials_hex"
  if hexTemplate.isNone && hexPartials.isEmpty then
    let template ← IO.ofExcept (req.getObjValAs? String "template")
    return respond id (render template data (strs "partials") P)
  -- バイト列の入力（`spec/spec.md` 2.0）：テンプレートとパーシャルを、バイト列にそろえる
  let template ← IO.ofExcept (req.getObjValAs? String "template")
  let tbytes ← match hexTemplate with
    | some h => match fromHex h with
      | some bs => pure bs
      | none => throw (IO.userError "invalid template_hex")
    | none => pure (encodeChars template.toList)
  let mut pbs : List (String × List Nat) :=
    (strs "partials").map fun (k, v) => (k, encodeChars v.toList)
  for (k, h) in hexPartials do
    match fromHex h with
    | some bs => pbs := (k, bs) :: pbs.filter (·.1 != k)
    | none => throw (IO.userError "invalid partials_hex")
  return respond id (renderBytes tbytes data pbs P)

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
