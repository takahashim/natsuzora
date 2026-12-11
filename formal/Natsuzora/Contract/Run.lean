import Natsuzora.Contract.Validate
import Natsuzora.Decode
import Natsuzora.Spec.Utf8

/-! Natsuzora Contract の実行に必要な定義だけ（証明を含まない）。Lean ワーカーは、このモジュールを import する。 -/

namespace Natsuzora.Contract

/-- スキーマ（バイト列）のパース。無効な UTF-8 は、パースエラー（`spec/contract.md`、「文字エンコーディング」）。 -/
def parseBytes (bs : List Nat) : Option Doc := do
  let cs ← decodeUtf8 bs
  let ts ← lex cs
  parseTokens ts

/-- スキーマ（文字の列）のパース。 -/
def parseChars (cs : List Char) : Option Doc := do
  let ts ← lex cs
  parseTokens ts

/-- 検証の結果。パースの失敗を含む。 -/
inductive COutcome where
  | parseError
  | valid
  | invalid (path : String)

def validateWith (d : Option Doc) (g : Target) (data : Value) : COutcome :=
  match d with
  | none => .parseError
  | some d =>
    match validateDoc d g data with
    | .ok => .valid
    | .error p => .invalid p

end Natsuzora.Contract
