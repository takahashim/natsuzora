# Natsuzora Contract の形式仕様（Lean）

バージョン: 0.1

`spec/formal.md`（Natsuzora 本体）と同じ考え方を、Natsuzora Contract（`spec/contract.md`、`spec/contract-bnf.md`）に適用する。
対象は言語（パース、検証、2 世代記法の `current` と `next`）で、CLI（`extract`、`diff`、`apply`、`write`、`sync`）は含めない。

## 構成

`formal/Natsuzora/` の下にある。

| 層 | ファイル | 内容 |
|----|----------|------|
| 仕様 | `Spec/ContractTypes.lean` | 型 `Ty`、文書 `Doc`、トークン `Tok` |
|  | `Spec/ContractLex.lean` | 字句規則：`Lexes cs ts`（最長一致） |
|  | `Spec/ContractParse.lean` | 文法：`DocP ts d`。行の規則と、差分マーカーの 2 世代への畳み込み（`Fold`） |
|  | `Spec/ContractValidate.lean` | 検証：`Valid`（合う）、`Bad`（誤りの位置）、`ValidDoc`、世代の表（`available`、`bodyFor`、`forTarget`） |
| 実装 | `Contract/Lex.lean`、`Parse.lean`、`Validate.lean`、`Run.lean` | 実行できる参照実装（Rust、Ruby と同じ振る舞い）。`Worker/ContractMain.lean` が JSONL ワーカー |
| 証明 | `Contract/LexProofs.lean` | `lex_iff`：`lex cs = some ts ↔ Lexes cs ts` |
|  | `Contract/ParseProofs.lean` | `parse_iff`：`parseTokens ts = some d ↔ DocP ts d` |
|  | `Contract/ValidateProofs.lean` | `validate_correct`：検証が成功するのは `Valid` のときだけで、誤りの位置は `Bad` が許す位置 |
|  | `Contract/Theorems.lean` | `contract_parse_correct`：スキーマ（文字の列）のパースは、字句規則と文法のとおり |

`Spec/` は、Natsuzora 本体と同じく、定義だけを置く（`check_spec.rb` が検査する）。

## 何が確かめられているか

| 対象 | 確かめ方 | 状態 |
|------|----------|------|
| 字句解析 | 証明（`lex_iff`） | 済み |
| パース（文字の列から文書まで） | 証明（`parse_iff`、`contract_parse_correct`） | 済み |
| 検証（`Valid`、`Bad`） | 証明（`validate_correct`、`validateDoc_valid`） | 済み。ただし、型参照の到達性の確認（`refsCheck`）が、仕様の `RefsAvailable` と一致することは、証明していない |
| Lean の参照実装と Rust、Ruby | 差分テスト（`spec/contract-difftest.md`） | 共有テストと生成した入力で一致 |
| 共有テストの強さ | 変異検査（`formal/mutation_contract.rb`、61 件）。実装の 1 か所を書き換えた Lean ワーカーを、共有テストが検出する | 60 件を検出。1 件は到達できない（等価） |
| `spec/contract.md` と `Spec/` | 規則 ID の対応、文法の値からの生成 | 未着手 |

実装（Rust、Ruby）と Lean の参照実装は、共有テスト（`tests/contract/*.json`）と、生成した入力（`natsuzora-difftest`）で照合する。
Lean ワーカーは `lake build contract_worker` で作り、環境変数 `NATSUZORA_CONTRACT_DIFFTEST_LEAN_CMD` で第 3 の実装として加える。

## 位置づけ

`Spec/` の関係式は、`spec/contract.md` と `spec/contract-bnf.md` の規則を Lean で書き直したものである。
証明が済んだ範囲（字句規則、文法、検証。型参照の到達性の確認を除く）は、`Spec/` が、Lean の参照実装の振る舞いを保証する。
Rust と Ruby の実装は、差分テストで、この参照実装と突き合わせる。食い違いが見つかったときは、文書（`contract.md`）を正として、実装と `Spec/` を直す。

## 仕様の選択

実装を作る過程で、文書に書かれていなかった点を、次のように決めた。

- 末尾に余計なトークンがあるスキーマ（`}`、`]`）は、パースエラー。
- 型の位置で入力が終わる（`a:`）スキーマは、パースエラー。
- 次期世代の本体だけが参照する未定義の型も、パースエラー。
- フィールドは 1 行に 1 つ。ブロックを閉じる `}` は行の先頭に置く（`contract.md`、「フィールド区切り」）。
