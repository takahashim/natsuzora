#!/usr/bin/env bash
# 夜間の照合：Lean ワーカーを基準に、Rust 実装と Ruby 実装を、大きな N の全列挙と生成器で比べる。
# PR ごとの検査（.github/workflows/formal.yml）は小さい N で、ここは大きい N で、時間を使う。
#
# 使い方:
#   ./nightly.sh <ケース名>      ケース名: chars6 charscrtab5 tagchars5 frag4 include3 bnf mutation generator all
#   SCALE=smoke ./nightly.sh all   縮小版（動作確認用。数十秒）
#
# 前提: ./check.sh で Lean のワーカーと生成器をビルド済みで、ruby/ で bundle install 済み。
# 出力（ケースの JSONL とログ）は NIGHTLY_DIR（既定は一時ディレクトリ）に置く。乖離があれば、
# ログに、Rust、Ruby、Lean の結果と、最小のケースが出る。
set -euo pipefail
cd "$(dirname "$0")"
ROOT=$(cd .. && pwd)
ENUM="$PWD/.lake/build/bin/enum"
OUT="${NIGHTLY_DIR:-$(mktemp -d)}"
mkdir -p "$OUT"
SCALE="${SCALE:-full}"
export NATSUZORA_DIFFTEST_LEAN_CMD="${NATSUZORA_DIFFTEST_LEAN_CMD:-formal/.lake/build/bin/worker}"

# 列挙：ケースを JSONL に書き出し、3 者で比べる（lean_check は、乖離があれば失敗する）
run_enum() {
  name=$1; shift
  echo "== $name"
  "$ENUM" "$@" > "$OUT/$name.jsonl"
  echo "$name: $(wc -l < "$OUT/$name.jsonl") cases"
  (cd "$ROOT/rust" && NATSUZORA_DIFFTEST_CASES="$OUT/$name.jsonl" \
    cargo test --release -p natsuzora-difftest --test lean_check -- --nocapture) 2>&1 | tee "$OUT/$name.log"
}

# 生成器：proptest が作ったケースを、Rust、Ruby、Lean で比べる（乱数は毎回変わる）
run_generator() {
  cases=100000
  [ "$SCALE" = smoke ] && cases=200
  echo "== generator ($cases cases)"
  (cd "$ROOT/rust" && PROPTEST_CASES=$cases \
    cargo test --release -p natsuzora-difftest --test differential -- --nocapture) 2>&1 | tee "$OUT/generator.log"
}

# 文字の列の全列挙で使う文字の集合（`spec/formal.md` の「全列挙」）。改行、CR、タブは printf で作る
A_CHARS=$(printf '{[]}-%% \na')
A_CRTAB=$(printf '{[]}-%% \na\r\t')
A_TAG=$(printf '{[]}-%% \na#/x.?!')

# 縮小版（SCALE=smoke）は、長さを小さくする
len() { if [ "$SCALE" = smoke ]; then echo "$1"; else echo "$2"; fi; }

case_chars6()      { run_enum chars6 "$(len 3 6)" "$A_CHARS"; }
case_charscrtab5() { run_enum charscrtab5 "$(len 3 5)" "$A_CRTAB"; }
case_tagchars5()   { run_enum tagchars5 "$(len 3 5)" "$A_TAG"; }
case_frag4()       { run_enum frag4 frag "$(len 2 4)"; }
case_include3()    { run_enum include3 include "$(len 1 3)"; }

# 文法の値（Spec/Bnf.lean）と、Lean ワーカーの構文判定を、全列挙で比べる（check_bnf.rb）
case_bnf() {
  echo "== bnf"
  ruby check_bnf.rb "$A_TAG" "$(len 3 5)" 2>&1 | tee "$OUT/bnf-tag.log"
  ruby check_bnf.rb --frag "$(len 2 3)" 2>&1 | tee "$OUT/bnf-frag.log"
  "$ENUM" include "$(len 1 3)" > "$OUT/bnf-include.jsonl"
  ruby check_bnf.rb --jsonl "$OUT/bnf-include.jsonl" 2>&1 | tee "$OUT/bnf-include.log"
}

# 変異検査：実装を 1 か所ずつ書き換えて、共有テストと spec.md の例で検出する（mutation.rb）
case_mutation() {
  echo "== mutation"
  if [ "$SCALE" = smoke ]; then ruby mutation.rb --only lex 2>&1 | tee "$OUT/mutation.log"
  else ruby mutation.rb --jobs 4 2>&1 | tee "$OUT/mutation.log"; fi
}

case "${1:-}" in
  chars6) case_chars6 ;;
  charscrtab5) case_charscrtab5 ;;
  tagchars5) case_tagchars5 ;;
  frag4) case_frag4 ;;
  include3) case_include3 ;;
  bnf) case_bnf ;;
  mutation) case_mutation ;;
  generator) run_generator ;;
  all) case_chars6; case_charscrtab5; case_tagchars5; case_frag4; case_include3; case_bnf; case_mutation; run_generator ;;
  *) echo "usage: $0 chars6|charscrtab5|tagchars5|frag4|include3|bnf|mutation|generator|all" >&2; exit 2 ;;
esac
echo "nightly.sh: ${1} ok (out: $OUT)"
