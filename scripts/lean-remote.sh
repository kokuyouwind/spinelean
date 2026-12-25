#!/usr/bin/env bash
# いまのコミットの Lean の全体ビルドを GitHub Actions の16台に頼み、できた成果物で lean/.lake/build を置き換える
# （`make lean-remote`。docs/decisions/2026-12-25-lean-shards.md）。Eval.lean のように、変えるとほとんどを作り直すファイルに使う。
#
# 先に push し、PR（draft でよい）を作っておく。頼んだあとで止めても、もう一度流せば続きから待つ。
# PR のラベル lean-build が「ビルド中」の印。つけるとビルドが始まり、終わると外れる（.github/workflows/lean-build.yml）。
# 成果物の名前は lean/ の中身のハッシュなので、同じ中身なら頼み直さずに受け取るだけになる。
# Lean のエラーで作れなかったモジュールは成果物に入らない。このあとの lake build がそこだけを作り、エラーを出す。
set -euo pipefail
cd "$(dirname "$0")/.."

wait_minutes="${LEAN_REMOTE_WAIT:-60}"
label=lean-build
say() { echo "lean-remote: $*"; }
die() { say "$@" >&2; exit 1; }

repo="$(git remote get-url origin | sed -E 's#\.git/?$##; s#.*[/:]([^/:]+/[^/:]+)$#\1#')"
branch="$(git symbolic-ref --short HEAD)"
head="$(git rev-parse HEAD)"
file="$(git rev-parse HEAD:lean).tar.gz"
[ -z "$(git status --porcelain -- lean)" ] || say "lean/ にコミットしていない変更がある。頼むのは HEAD の中身で、変更した分は手元で作り直す"

asset_id() {
  gh api "repos/$repo/releases?per_page=100" \
    --jq ".[] | select(.draft and .tag_name == \"$label\") | .assets[] | select(.name == \"$file\" and .state == \"uploaded\") | .id"
}

request() {
  local pr sha mergeable
  read -r pr sha < <(gh api "repos/$repo/pulls?state=open&head=${repo%%/*}:$branch" --jq '.[0] // empty | "\(.number) \(.head.sha)"') \
    || die "ブランチ $branch の PR がない。先に push して、PR（draft でよい）を作る"
  [ "$sha" = "$head" ] || die "PR #$pr の先頭（${sha:0:8}）が HEAD（${head:0:8}）と違う。先に push する"
  # push の直後は、GitHub がまだ調べていなくて unknown になる
  for _ in 1 2 3 4 5 6; do
    mergeable="$(gh api "repos/$repo/pulls/$pr" --jq .mergeable_state)"
    [ "$mergeable" = unknown ] || break
    sleep 5
  done
  [ "$mergeable" != dirty ] || die "PR #$pr が main とぶつかっているので、Actions が動かない。先に main を取り込む"
  gh api "repos/$repo/issues/$pr/labels" -f "labels[]=$label" --silent
  say "PR #$pr のビルドを頼んだ"
}

labels() { gh api "repos/$repo/pulls?state=open&head=${repo%%/*}:$branch" --jq '.[0].labels[]?.name'; }

requested=
deadline=$((SECONDS + wait_minutes * 60))
until id="$(asset_id)" && [ -n "$id" ]; do
  [ "$SECONDS" -lt "$deadline" ] || die "$wait_minutes 分待っても終わらない。PR の Actions の画面を見る。ビルドが動いていなければ、ラベル $label を外してからやり直す"
  # 読めなかったとき（通信の失敗）は、終わったと取り違えないように、待ってから見直す
  if ! names="$(labels)" || grep -qx "$label" <<< "$names"; then
    sleep 20
  elif [ -z "$requested" ]; then
    request
    requested=yes
  else
    # ラベルが外れるのは成果物を置いたあとなので、もう一度だけ見る
    id="$(asset_id)"
    [ -n "$id" ] || die "ビルドが終わったのに成果物がない。PR の Actions の画面を見る"
    break
  fi
done

part=lean/.lake/remote
rm -rf "$part"
mkdir -p "$part"
gh api -H "Accept: application/octet-stream" "repos/$repo/releases/assets/$id" | tar -C "$part" -xzf -
rm -rf lean/.lake/build
mv "$part/build" lean/.lake/build
rmdir "$part"
say "lean/.lake/build を置き換えた（$file）"
