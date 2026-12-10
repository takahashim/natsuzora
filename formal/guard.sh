#!/bin/sh
# コマンドを動かし、Lean のプロセスのメモリが上限を超えたら止める。
# macOS では ulimit -v や -d が使えず、Lean の -M や -T も、評価の暴走（カーネルでの
# `rfl` など）を止めない。そのため、外から 0.5 秒ごとに見張る。
# 使い方: ./guard.sh lake build Natsuzora.Proofs
# 上限は環境変数 GUARD_MB（既定は 2500）で変える。
LIMIT_MB="${GUARD_MB:-2500}"
LIMIT_KB=$((LIMIT_MB * 1024))
"$@" &
pid=$!
while kill -0 "$pid" 2>/dev/null; do
  big=$(ps -A -o pid=,rss=,comm= | awk -v lim="$LIMIT_KB" '$3 ~ /lean$/ && $2 > lim {print $1}')
  if [ -n "$big" ]; then
    # shellcheck disable=SC2086
    kill $big 2>/dev/null
    kill "$pid" 2>/dev/null
    wait "$pid" 2>/dev/null
    echo "guard.sh: Lean のメモリが ${LIMIT_MB} MB を超えたので止めた: $*" >&2
    exit 2
  fi
  sleep 0.5
done
wait "$pid"
