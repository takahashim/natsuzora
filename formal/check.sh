#!/bin/sh
# 形式仕様の検査（Lean の証明のビルド）を、軽く行う。
# モジュールを依存の順に 1 つずつ作るので、同時に走る Lean は 1 つで済む。
# 全体で約 11 秒、プロセス 1 つあたり約 700 MB。`lake build` を直接使うと、Lake が複数の
# Lean を同時に走らせ、その分のメモリを一度に使う。
set -e
cd "$(dirname "$0")"
ruby check_spec.rb
for m in Spec.Types Spec.Chars Spec.Utf8 Spec.Lex Spec.Trim Spec.Grammar Spec.Prim Spec.Html Spec.Eval Spec.Render \
         Spec.ContractTypes Spec.ContractLex Spec.ContractParse Spec.ContractValidate Spec.ContractSyntax Spec.ContractRelaxed Spec.ContractBnf Error Value Lexer Parser Eval Proofs Grammar ParseTag ParseBlocks \
         LexGrammar LexProofs TrimProofs EndToEnd TrimSpec RenderExamples RenderInclude RenderParsed RenderGolden \
         Semantics SemanticsProofs SemanticsProperties PrimSpec Independent Literal Decode Run Utf8 RenderBytes \
         SpecLemmas SpecAccepts SpecRender BnfLang BnfDocProofs BnfForward ContextFloor ContextSim ContextUrl ContextValue ContextTighten ContextStatements Theorems \
         Contract.Ast Contract.Lex Contract.Parse Contract.Validate Contract.Run Contract.LexProofs Contract.ValidateProofs Contract.ParseProofs Contract.RefsProofs Contract.Theorems ContractBnfProofs ContractCleanProofs; do
  ./guard.sh lake build "Natsuzora.$m"
done
# 主要な定理の公理：標準の 3 つ以外（sorryAx、Lean.ofReduceBool など）に頼らない
out=$(./guard.sh lake env lean Natsuzora/Audit.lean 2>&1) || { echo "$out"; echo "公理の検査を実行できない"; exit 1; }
echo "$out" | grep -c "depends on axioms" | xargs echo "公理の検査: 定理の数"
if echo "$out" | grep -E "sorryAx|ofReduceBool" >/dev/null || echo "$out" | grep -E "error" >/dev/null; then
  echo "$out"; echo "公理の検査に失敗"; exit 1
fi
if echo "$out" | grep "depends on axioms" | grep -vE "^'[A-Za-z_.0-9]+' depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$" >/dev/null; then
  echo "$out"; echo "標準以外の公理がある"; exit 1
fi
# 共有テストの全件（gen_golden.rb --shared が書き出す）。1 ファイルずつ作るので、メモリは増え続けない
for f in Natsuzora/Shared/*.lean; do
  ./guard.sh lake build "Natsuzora.Shared.$(basename "$f" .lean)"
done
# 上の一覧にないモジュールと、ワーカーと生成器
./guard.sh lake build Natsuzora worker contract_worker enum front bnfdoc
