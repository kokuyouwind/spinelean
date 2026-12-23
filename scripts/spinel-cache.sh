#!/usr/bin/env bash
# Spinel のコンパイル結果のキャッシュ（.cache/spinel。harness/runners.rb の run_spinel）を、共有の置き場所を通して作業環境の間で使い回す
# （docs/decisions/2026-12-23-share-spinel-cache.md）。make check が最初に unpack、すべて通ったあとに publish を呼ぶ。
#   unpack   … 共有の置き場所にある束のうち、まだ展開していないものを手元のキャッシュに足す
#   publish  … この make check で使った項目のうち、どの束にもないものを新しい束にして共有の置き場所に足す
# 置き場所のディレクトリがない・書けない・xz がないときは何もしない（いつもどおりコンパイルする）。どの失敗でも make check は止めない。
#
# 項目の名前は「ソースの中身 + Spinel の実行ファイルの中身とバージョン表示」の SHA256 なので、古い項目が別のプログラムに使われることはない。
# 名前に入っていないランタイムのライブラリ・ヘッダーと C コンパイラが違う環境のものは混ざらないように、束をその組（tools_id）ごとに分けて置く。
#
# 置き場所 ROOT の形: ROOT/<tools_id>/<日時>-<PID>.tar.xz。束は足すだけで書き換えないので、並行する publish はぶつからない。
# max_bundles を超えたら、この make check で使った項目を1つの束にまとめて、古い束を消す。
set -uo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
shared_root="${SPINELEAN_SHARED_SPINEL_CACHE:-/mnt/project-files/spinel-cache}"
cache="${SPINEL_CACHE_DIR:-$root/.cache/spinel}"
state="$cache/.shared"        # 展開した束の名前（bundles）、束に入っている項目（keys）、この make check の始まりの印（start）
max_bundles=20

say() { echo "spinel-cache: $*"; }
skip() { say "$*"; exit 0; }

[ "${SPINEL_CACHE:-1}" != 0 ] || skip "SPINEL_CACHE=0 なので使わない"
[ -n "${SPINEL:-}" ] || skip "SPINEL が未設定なので使わない"
[ -d "$(dirname "$shared_root")" ] || skip "共有の置き場所（$shared_root）がないので使わない"
command -v xz > /dev/null || skip "xz がないので共有しない"

tools_id() {
  local home
  home="$(cd "$(dirname "$(readlink -f "$SPINEL")")/.." && pwd)"
  { sha256sum < "$SPINEL"
    [ ! -d "$home/lib" ] || (cd "$home/lib" && find . -type f \( -name '*.a' -o -name '*.h' -o -name '*.c' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum)
    "${CC:-cc}" --version
    uname -m
  } 2>/dev/null | sha256sum | cut -c1-16
}

mkdir -p "$state"
touch "$state/bundles" "$state/keys"
shared="$shared_root/$(tools_id)"

unpack() {
  local bundle name tmp n=0
  for bundle in "$shared"/*.tar.xz; do
    [ -f "$bundle" ] || continue
    name="$(basename "$bundle")"
    ! grep -qxF "$name" "$state/bundles" || continue
    tmp="$(mktemp -d "$cache/tmp-unpack-XXXXXX")"
    # 全部展開できたものだけを、項目ごとに rename で置く（途中で束が消えても書きかけの項目は残らない）
    if xz -dc "$bundle" | tar -C "$tmp" -xf -; then
      ls "$tmp" >> "$state/keys"
      (cd "$tmp" && for k in *; do [ -d "$cache/$k" ] || mv -T "$k" "$cache/$k"; done)
      echo "$name" >> "$state/bundles"
      n=$((n + 1))
    else
      say "$name を展開できなかったので飛ばす"
    fi
    rm -rf "$tmp"
  done
  say "束を $n 個展開した（キャッシュは $(ls "$cache" | wc -l) 件）"
  # これより後に使った項目（run_spinel が使うたびに更新時刻を新しくする）を publish が選ぶ
  touch "$state/start"
}

publish() {
  [ -f "$state/start" ] || skip "unpack をしていないので足さない"
  mkdir -p "$shared" 2>/dev/null || skip "$shared を作れないので足さない"
  local used new name old="" count
  used="$(cd "$cache" && find . -mindepth 1 -maxdepth 1 -type d -newer .shared/start ! -name '.*' ! -name 'tmp-*' -printf '%f\n' | LC_ALL=C sort)"
  new="$(comm -23 <(echo "$used") <(LC_ALL=C sort -u "$state/keys"))"
  [ -n "$new" ] || skip "足す項目はない"
  count="$(ls "$shared"/*.tar.xz 2>/dev/null | wc -l)"
  if [ "$count" -ge "$max_bundles" ]; then
    new="$used"
    old="$(ls "$shared"/*.tar.xz)"
  fi
  name="$(date +%Y%m%d%H%M%S)-$$.tar.xz"
  # どの実行ファイルにも同じランタイムが入っているので、辞書を1つ分より大きくすると約7分の1に縮む
  if echo "$new" | tar -C "$cache" -cf - -T - | xz -T0 --lzma2=preset=1,dict=4MiB > "$shared/.part-$name" && mv "$shared/.part-$name" "$shared/$name"; then
    echo "$name" >> "$state/bundles"
    echo "$new" >> "$state/keys"
    [ -z "$old" ] || echo "$old" | xargs -d '\n' rm -f
    say "$(echo "$new" | wc -l) 件を足した（$name、$(du -h "$shared/$name" | cut -f1)）"
  else
    rm -f "$shared/.part-$name"
    say "書き込めなかったので足さない"
  fi
}

case "${1:-}" in
  unpack) unpack ;;
  publish) publish ;;
  *) echo "使い方: $0 unpack | publish" >&2; exit 2 ;;
esac
exit 0
