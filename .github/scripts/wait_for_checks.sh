#!/usr/bin/env bash
# Wait until the checks of the commit have finished, and succeed if the ones
# named in the arguments passed and none failed. Run by a release workflow,
# which is started by a tag that is usually pushed right after the merge, while
# the checks of that commit are still running. The jobs of the release
# workflows ("Check", "Publish", ...) are not among the checks.
#
#   GH_TOKEN=... GITHUB_REPOSITORY=... GITHUB_SHA=... \
#     wait_for_checks.sh "Rust Tests" "Verus" ...
set -u

required=("$@")
own='["Check", "Publish"]'

for attempt in $(seq 1 120); do
  runs=$(gh api "repos/$GITHUB_REPOSITORY/commits/$GITHUB_SHA/check-runs?per_page=100" \
    --jq ".check_runs | map(select(.name as \$n | $own | index(\$n) | not)) | map({name, conclusion})")
  echo "$runs" | jq -r '.[] | "\(.conclusion // "pending")\t\(.name)"'
  if ! echo "$runs" | jq -e 'any(.[]; .conclusion == "failure" or .conclusion == "cancelled" or .conclusion == "timed_out") | not' >/dev/null; then
    echo "::error::a check failed on this commit"
    exit 1
  fi
  missing=0
  for name in "${required[@]}"; do
    echo "$runs" | jq -e --arg n "$name" 'any(.[]; .name == $n and .conclusion == "success")' >/dev/null || missing=1
  done
  # Every check that exists is done, and the required ones passed.
  if [ "$missing" = 0 ] && echo "$runs" | jq -e 'all(.[]; .conclusion != null)' >/dev/null; then
    exit 0
  fi
  echo "waiting for the checks of $GITHUB_SHA ($attempt)"
  sleep 30
done
echo "::error::the checks did not finish in an hour"
exit 1
