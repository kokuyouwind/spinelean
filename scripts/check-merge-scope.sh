#!/usr/bin/env bash
# スレッドが自分で PR をマージしてよいか（運用規則に触れていないか）を機械的に判定する。
#   使い方: scripts/check-merge-scope.sh [BASE] [HEAD]   （既定: origin/main と HEAD）
#   終了コード 0 = 人の承認なしでマージしてよい範囲 / 1 = 規則ファイルに触れているので人がマージする / 2 = 判定できない
# 判定できないときは「人がマージする」側に倒す（fail closed）。
set -uo pipefail
cd "$(dirname "$0")/.."

base=${1:-origin/main}
head=${2:-HEAD}

if ! files=$(git diff --name-only "$base...$head" 2>/dev/null); then
  echo "merge-scope: $base...$head の差分を取れません（git fetch origin main を先に実行）" >&2
  exit 2
fi

# 運用規則・信頼の前提に関わるファイル。ここに触れる PR は黒曜さんがマージする
protected='^(CLAUDE\.md|\.claude/|\.github/|Makefile$|scripts/|lean/lean-toolchain$|lean/lakefile|lean/lake-manifest\.json$|tla/vendor/)'

hits=$(printf '%s\n' "$files" | grep -E "$protected" || true)
if [ -n "$hits" ]; then
  echo "merge-scope: 規則・信頼の前提に関わるファイルを変更しています。人の承認を待ってください:" >&2
  printf '  %s\n' $hits >&2
  exit 1
fi
echo "merge-scope: ok（規則ファイルへの変更なし、$(printf '%s\n' "$files" | grep -c . ) files）"
