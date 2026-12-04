#!/usr/bin/env bash
# 定理の主張と定義が、基準のコミットから変わっていないかを調べる。
#
#   scripts/statement-diff.sh [基準のコミット]      （既定は origin/main）
#
# 証明の書き直しやファイルの移動（リファクタリング）のあとに手で流す。基準のコミットと今の作業ツリーの両方をビルドして、
# lean/SpinelSem/ の全定数の型（定理なら主張）と定義の値を比べる（scripts/StatementDump.lean・scripts/statement_diff.rb）。
# 前からある名前の型か定義の値が変わっていれば、終了ステータスは 1。消えた名前・足した名前は知らせるだけ。
#
# 基準のコミットは一時的な作業ツリー（git worktree）に取り出してビルドする。今のビルドの成果物（lean/.lake）を写してから
# ビルドするので、かかるのは基準との差のぶんだけ。2つのビルドが要るので make check には入れていない。
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
base=${1:-origin/main}
ruby=${CRUBY:-ruby}

work=$(mktemp -d)
cleanup() {
  git -C "$root" worktree remove --force "$work/base" > /dev/null 2>&1 || true
  rm -rf "$work" || true
}
trap cleanup EXIT

# $1 のリポジトリをビルドして、全定数の型と値のハッシュを $2 に書く
dump() {
  (
    cd "$1/lean"
    lake build > "$work/build.log" 2>&1 || { cat "$work/build.log" >&2; echo "statement-diff: $1 がビルドできません" >&2; exit 1; }
    mods=$(find SpinelSem -name '*.lean' | sort | sed 's/\.lean$//; s#/#.#g')
    lake env lean --run "$root/scripts/StatementDump.lean" SpinelSem $mods > "$2"
  )
}

echo "statement-diff: 基準は $base（$(git -C "$root" rev-parse --short "$base")）" >&2
git -C "$root" worktree add --detach "$work/base" "$base" > /dev/null 2>&1
if [ -d "$root/lean/.lake" ]; then cp -r "$root/lean/.lake" "$work/base/lean/.lake"; fi
dump "$work/base" "$work/base.tsv"
dump "$root" "$work/new.tsv"
"$ruby" "$root/scripts/statement_diff.rb" "$work/base.tsv" "$work/new.tsv"
