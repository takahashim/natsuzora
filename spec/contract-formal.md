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

`Spec/` は、Natsuzora 本体と同じく、定義だけを置く（`check_spec.rb` が検査する）。

## 何が確かめられているか

| 対象 | 確かめ方 | 状態 |
|------|----------|------|
| 字句解析 | 証明（`lex_iff`） | 済み |
| パース（`Spec/ContractParse.lean` と `Contract/Parse.lean`） | Rust、Ruby、Lean の差分テスト（`spec/contract-difftest.md`） | 証明は未着手 |
| 検証（`Spec/ContractValidate.lean` と `Contract/Validate.lean`） | 同上 | 証明は未着手 |
| `spec/contract.md` と `Spec/` | 規則 ID の対応、文法の値からの生成 | 未着手 |

実装（Rust、Ruby）と Lean の参照実装は、共有テスト（`tests/contract/*.json`）と、生成した入力（`natsuzora-difftest`）で照合する。
Lean ワーカーは `lake build contract_worker` で作り、環境変数 `NATSUZORA_CONTRACT_DIFFTEST_LEAN_CMD` で第 3 の実装として加える。

## 位置づけ

`Spec/` の関係式は、`spec/contract.md` と `spec/contract-bnf.md` の規則を Lean で書き直したものである。
証明が済んだ範囲（字句規則）は、`Spec/` が、実装の振る舞いを保証する。
証明がまだの範囲は、`Spec/` と実装を、差分テストが突き合わせている段階で、食い違いが見つかったときは、文書（`contract.md`）を正として、実装と `Spec/` を直す。

## 仕様の選択

実装を作る過程で、文書に書かれていなかった点を、次のように決めた。

- 末尾に余計なトークンがあるスキーマ（`}`、`]`）は、パースエラー。
- 型の位置で入力が終わる（`a:`）スキーマは、パースエラー。
- 次期世代の本体だけが参照する未定義の型も、パースエラー。
- フィールドは 1 行に 1 つ。ブロックを閉じる `}` は行の先頭に置く（`contract.md`、「フィールド区切り」）。
