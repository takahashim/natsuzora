import Natsuzora.Spec.Eval
import Natsuzora.Spec.Utf8

/-! `render` の参照仕様（`spec.md` §6）と、バイト列の入口（§2.0）。 -/

namespace Natsuzora

/-- `Except` の結果を、`render` の結果に直す。 -/
def toOutcome : Except Error String → Outcome
  | .ok out => .ok out
  | .error e => .error e

/-- `render` の参照仕様（実装の関数を使わない形）。`P` は方針（§4.7.7）。出力の文脈の解析（§4.7.1）は、構文解析の
あと、入力データの検査の前に行う（§6）。 -/
inductive RenderSpec (P : Policy) (src : String) (data : Value) (ps : List (String × String)) :
    Outcome → Prop where
  | reject (h : ¬ ∃ nodes, Loads src nodes) : RenderSpec P src data ps (.error .parse)
  | context (nodes : List Node) (hl : Loads src nodes) (hk : analyzeNodes P .data nodes = none) :
      RenderSpec P src data ps (.error .context)
  | bad_data (nodes : List Node) (hl : Loads src nodes) (hk : (analyzeNodes P .data nodes).isSome)
      (hd : ¬ RootOk data) :
      RenderSpec P src data ps (.error .type)
  | run (nodes : List Node) (kvs : List (String × Value)) (r : Except Error String)
      (hl : Loads src nodes) (hk : (analyzeNodes P .data nodes).isSome) (hd : data = .obj kvs)
      (hv : RootOk data) (he : Eval P ps [] { root := kvs } .data (.nodes nodes) r) :
      RenderSpec P src data ps (toOutcome r)

/-- パーシャルのバイト列から、読み込む本文を得る（§2.0、§4.6.2.1）。有効な UTF-8 なら、復号した文字列。
無効なら、字句解析に必ず失敗する本文 `{[`（`include` を評価する時点で構文エラーになる）。 -/
inductive PartialSource : List Nat → String → Prop where
  | valid (cs : List Char) : PartialSource (encodeChars cs) (String.ofList cs)
  | invalid (bs : List Nat) : ¬ ValidUtf8 bs → PartialSource bs "{["

/-- パーシャルの一覧：名前はそのまま、中身のバイト列を、読み込む本文にする。 -/
inductive PartialsSource : List (String × List Nat) → List (String × String) → Prop where
  | nil : PartialsSource [] []
  | cons (k : String) (b : List Nat) (s : String) (rest : List (String × List Nat))
      (rest' : List (String × String)) :
      PartialSource b s → PartialsSource rest rest' →
      PartialsSource ((k, b) :: rest) ((k, s) :: rest')

/-- バイト列の入力の描画（§2.0、§6）。テンプレートが無効な UTF-8 なら、字句解析より先に、入力データやパーシャルが
何であっても構文エラー。有効なら、復号した文字列を、`RenderSpec` で描画する。 -/
inductive RenderBytesSpec (P : Policy) (bs : List Nat) (data : Value) (pbs : List (String × List Nat)) :
    Outcome → Prop where
  | invalid (h : ¬ ValidUtf8 bs) : RenderBytesSpec P bs data pbs (.error .parse)
  | valid (cs : List Char) (h : encodeChars cs = bs) (ps : List (String × String))
      (hps : PartialsSource pbs ps) (o : Outcome)
      (hr : RenderSpec P (String.ofList cs) data ps o) : RenderBytesSpec P bs data pbs o

end Natsuzora
