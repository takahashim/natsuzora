import Natsuzora.Eval
import Natsuzora.Decode
import Natsuzora.Spec.Utf8

/-! 実行に必要な定義だけ（証明を含まない）。Lean ワーカーは、このモジュールだけを import する。
変異検査（`mutation.rb`）は、実装を書き換えて、このモジュールとワーカーだけをビルドする。 -/

namespace Natsuzora

/-- パーシャルのバイト列を、読み込む本文にする：無効なら、字句解析に必ず失敗する `{[`。 -/
def partialSource (bs : List Nat) : String :=
  match decodeUtf8 bs with
  | some cs => String.ofList cs
  | none => "{["

/-- バイト列の入力の描画。 -/
def renderBytes (bs : List Nat) (data : Value) (pbs : List (String × List Nat))
    (P : Policy := defaultPolicy) : Outcome :=
  match decodeUtf8 bs with
  | none => .error .parse
  | some cs => render (String.ofList cs) data (pbs.map fun (k, b) => (k, partialSource b)) P

end Natsuzora
