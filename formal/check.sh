#!/bin/sh
# 形式仕様の検査（Lean の証明のビルド）を、軽く行う。
# モジュールを依存の順に 1 つずつ、優先度を下げて作るので、同時に走る Lean は 1 つで済む。
# 全体で約 11 秒、プロセス 1 つあたり約 700 MB。`lake build` を直接使うと、Lake が複数の
# Lean を同時に走らせ、その分のメモリを一度に使う。
set -e
cd "$(dirname "$0")"
for m in Error Value Lexer Parser Eval Proofs Grammar ParseTag ParseBlocks \
         LexGrammar LexProofs TrimProofs EndToEnd RenderExamples; do
  nice -n 19 lake build "Natsuzora.$m"
done
# 上の一覧にないモジュールと、ワーカーと生成器
nice -n 19 lake build Natsuzora worker enum
