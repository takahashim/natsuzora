import Lean.Data.Json
import Natsuzora.Contract.Run

/-! Natsuzora Contract の Lean ワーカー（`spec/contract-difftest.md`）。JSONL のプロトコルに答える。
JSON と `Value`、文書の変換は、入出力の層なので `partial` で書く。 -/

open Lean Natsuzora Natsuzora.Contract

/-- JSON の数値：小数点か指数をもつものは、`3.0` のように整数とみなせる値も、浮動小数点数（`spec/contract.md`、「検証」）。 -/
def decodeNumber (n : JsonNumber) : Value :=
  if n.exponent == 0 then .int n.mantissa else .float

partial def decode : Json → Value
  | .null => .null
  | .bool b => .bool b
  | .num n => decodeNumber n
  | .str s => .str s
  | .arr xs => .arr (xs.toList.map decode)
  | .obj kvs => .obj (kvs.toList.map fun (k, v) => (k, decode v))

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def fromHex (s : String) : Option (List Nat) :=
  let rec go : List Char → Option (List Nat)
    | [] => some []
    | a :: b :: r => do pure (((← hexVal a) * 16 + (← hexVal b)) :: (← go r))
    | _ => none
  go s.toList

def scalarName : Scalar → String
  | .string => "string" | .integer => "integer" | .bool => "bool" | .scalar => "scalar"

def markerJson : Option Marker → Json
  | none => Json.null
  | some .added => "added"
  | some .removed => "removed"
  | some .changed => "changed"

mutual
  partial def tyJson : Ty → Json
    | .scalar s m =>
      let base := [("kind", Json.str "scalar"), ("type", Json.str (scalarName s))]
      Json.mkObj (match m with
        | .none => base
        | .nullable => base ++ [("modifier", Json.str "nullable")]
        | .required => base ++ [("modifier", Json.str "required")])
    | .obj ps => propsJson ps
    | .arr t => Json.mkObj [("kind", "array"), ("items", tyJson t)]
    | .ref n => Json.mkObj [("kind", "ref"), ("name", Json.str n)]

  partial def propsJson (ps : Props) : Json :=
    let rec items : Props → List (String × Json)
      | .nil => []
      | .cons k t r => (k, tyJson t) :: items r
    let names := ps.names
    Json.mkObj ([("kind", Json.str "object"), ("properties", Json.mkObj (items ps))] ++
      (if names.isEmpty then [] else [("required", Json.arr (names.map Json.str).toArray)]))
end

def docJson (d : Doc) : Json :=
  let types := d.types.map fun (k, t) =>
    (k, Json.mkObj [("marker", markerJson t.marker), ("contract", propsJson t.body),
      ("next", (t.nxt.map propsJson).getD Json.null)])
  let fields := d.fields.map fun (k, f) =>
    (k, Json.mkObj [("marker", markerJson f.marker), ("current", tyJson f.cur),
      ("next", (f.nxt.map tyJson).getD Json.null)])
  Json.mkObj [("types", Json.mkObj types), ("fields", Json.mkObj fields)]

def handle (line : String) : IO Json := do
  let req ← IO.ofExcept (Json.parse line)
  let id := req.getObjValD "id"
  let doc : Option Doc ← match (req.getObjValAs? String "schema_hex").toOption with
    | some h => match fromHex h with
      | some bs => pure (parseBytes bs)
      | none => throw (IO.userError "invalid schema_hex")
    | none => pure (parseChars (← IO.ofExcept (req.getObjValAs? String "schema")).toList)
  let fail (kind : String) (extra : List (String × Json) := []) :=
    Json.mkObj ([("id", id), ("ok", false), ("error", Json.str kind)] ++ extra)
  match req.getObjVal? "data" with
  | .error _ =>
    match doc with
    | none => return fail "ParseError"
    | some d => return Json.mkObj [("id", id), ("ok", true), ("document", docJson d)]
  | .ok data =>
    let target := match (req.getObjValAs? String "target").toOption with
      | some "next" => Target.next
      | _ => Target.current
    match validateWith doc target (decode data) with
    | .parseError => return fail "ParseError"
    | .valid => return Json.mkObj [("id", id), ("ok", true)]
    | .invalid p => return fail "ValidationError" [("path", Json.str p)]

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
