#!/usr/bin/env bash
# sorry / admit / axiom / native_decide / unsafe などの禁止事項と、#print axioms の結果を検査する。
set -euo pipefail
cd "$(dirname "$0")/../lean"

fail=0
# コメント行を除いたソースから禁止語を探す（Checks.lean 自体のコメントは対象外）
files=$(find SpinelSem SpinelSem.lean SpinelRun.lean Checks.lean -name '*.lean')
for pat in '\bsorry\b' '\badmit\b' '^\s*axiom\b' '\bnative_decide\b' '@\[implemented_by' '@\[extern' '\bunsafe\b'; do
  if grep -nE --exclude-dir=.lake "$pat" $files | grep -vE '^[^:]+:[0-9]+:\s*(--|/-)' ; then
    echo "check-proofs: 禁止パターンが見つかりました: $pat" >&2
    fail=1
  fi
done

# #print axioms の出力を集めて、許可された axiom だけかを確認する
out=$(lake env lean Checks.lean 2>&1) || { echo "$out" >&2; echo "check-proofs: Checks.lean がコンパイルできません" >&2; exit 1; }
allowed='propext|Classical.choice|Quot.sound'
bad=$(echo "$out" | grep -oE "(depends on axioms: \[[^]]*\])" | tr -d '[]' | sed 's/depends on axioms: //' | tr ',' '\n' | sed 's/^ *//' | grep -vE "^($allowed)$" | grep -v '^$' || true)
if [ -n "$bad" ]; then
  echo "check-proofs: 許可されていない axiom: $bad" >&2
  fail=1
fi
if echo "$out" | grep -q sorryAx; then
  echo "check-proofs: sorryAx に依存する定理があります" >&2
  fail=1
fi

theorems=$(echo "$out" | grep -c "axioms" || true)
if [ "$fail" -ne 0 ]; then exit 1; fi
echo "check-proofs: ok (#print axioms: ${theorems} 件)"
