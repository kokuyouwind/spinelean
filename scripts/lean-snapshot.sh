#!/usr/bin/env bash
# lake build の成果物（lean/.lake/build）の使い回し（docs/decisions/2026-12-08-lean-snapshot.md）。
#   pack OUT      … ビルド済みの lean/.lake/build を OUT（.tar.gz）に固める
#   unpack [SRC]  … lean/.lake/build が空のときだけ、SRC（既定は $SPINELEAN_LEAN_SNAPSHOT、なければ新しいほうの /mnt/project-files/lean-snapshot/ か /opt/spinelean/）から展開する
#   publish       … マージ後の main の成果物で共有フォルダのスナップショットを置き換える（下の publish を参照）
#   build OUT     … lake build をして pack する（クラウド環境のセットアップスクリプトが main で呼ぶ）
# 展開した成果物が古くても安全: lake はソースと依存の内容のハッシュで再ビルドの要否を決めるので、
# 変わったファイルとその依存先だけが作り直される。スナップショットがない・版が違うときは何もせず、いつもどおり全部ビルドする。
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
lean_dir="$root/lean"
build_dir="$lean_dir/.lake/build"
# 置き場所: 環境の中（セットアップスクリプトが作る）と、プロジェクトの共有フォルダ（定期的に作り直す）。新しいほうを使う
shared_snapshot="${SPINELEAN_SHARED_SNAPSHOT:-/mnt/project-files/lean-snapshot/lean-snapshot.tar.gz}"
env_snapshot=/opt/spinelean/lean-snapshot.tar.gz
default_src() {
  [ -n "${SPINELEAN_LEAN_SNAPSHOT:-}" ] && { echo "$SPINELEAN_LEAN_SNAPSHOT"; return; }
  if [ -f "$shared_snapshot" ] && { [ ! -f "$env_snapshot" ] || [ "$shared_snapshot" -nt "$env_snapshot" ]; }; then
    echo "$shared_snapshot"
  else
    echo "$env_snapshot"
  fi
}

# スナップショットを使ってよい条件: Lean の版（lean-toolchain）が同じこと
toolchain() { cat "$lean_dir/lean-toolchain"; }

pack() {
  local out="$1" tmp
  [ -d "$build_dir/lib" ] || { echo "lean-snapshot: $build_dir/lib がない。先に lake build する" >&2; exit 1; }
  mkdir -p "$(dirname "$out")"
  tmp="$(mktemp -d)"
  toolchain > "$tmp/lean-toolchain"
  git -C "$root" rev-parse HEAD > "$tmp/commit" 2>/dev/null || echo unknown > "$tmp/commit"
  # 共有フォルダは1ファイル 500 MiB まで。-3 では 2026-12-11 に越えたので -6 にする（-9 は数 % しか縮まず7分かかる）
  tar -C "$lean_dir/.lake" -cf - build | gzip -6 > "$tmp/build.tar.gz"
  tar -C "$tmp" -cf "$out.part.$$" lean-toolchain commit build.tar.gz
  mv "$out.part.$$" "$out"
  rm -rf "$tmp"
  echo "lean-snapshot: packed $(du -h "$out" | cut -f1) -> $out"
}

unpack() {
  local src="${1:-$(default_src)}" tmp
  if [ -d "$build_dir/lib" ] && [ -n "$(ls -A "$build_dir/lib" 2>/dev/null)" ]; then
    echo "lean-snapshot: $build_dir は空でないので展開しない"; return 0
  fi
  if [ ! -f "$src" ]; then
    echo "lean-snapshot: $src がないので全部ビルドする"; return 0
  fi
  tmp="$(mktemp -d)"
  trap 'rm -rf "$tmp"' RETURN
  tar -C "$tmp" -xf "$src"
  if [ "$(cat "$tmp/lean-toolchain")" != "$(toolchain)" ]; then
    echo "lean-snapshot: lean-toolchain が違う（$(cat "$tmp/lean-toolchain") と $(toolchain)）ので使わない"; return 0
  fi
  mkdir -p "$lean_dir/.lake"
  tar -C "$lean_dir/.lake" -xzf "$tmp/build.tar.gz"
  echo "lean-snapshot: 展開した（$src、作成時のコミット $(cat "$tmp/commit")）"
}

# マージしたスレッドの作業コピー（main を取り込んだあと）で呼ぶ。次の3つを満たすときだけ共有フォルダを置き換える。満たさなければ何もせず 0 で終わる。
#   - lean/ に未コミットの変更がなく、HEAD が origin/main に含まれる（main の状態そのもの）
#   - lake build が通る（成果物が HEAD に追いついている。直前に取り込んだ分の作り直しはここで済ませる）
#   - いまの共有スナップショットの作成コミットが HEAD の祖先（同じ・古いものだけを新しくする。並行するスレッドで新旧が逆転しない）
# 書き込みは pack の一時ファイルを mv で入れ替えるので、読む側は壊れた中身を見ない。
publish() {
  local out="$shared_snapshot" cur
  git -C "$root" fetch -q origin main || { echo "lean-snapshot: git fetch に失敗したので置き換えない"; return 0; }
  [ -z "$(git -C "$root" status --porcelain -- lean)" ] || { echo "lean-snapshot: lean/ に未コミットの変更があるので置き換えない"; return 0; }
  git -C "$root" merge-base --is-ancestor HEAD origin/main || { echo "lean-snapshot: HEAD は main の状態ではないので置き換えない（main を取り込んでマージ済みにしてから）"; return 0; }
  (cd "$lean_dir" && lake build) || { echo "lean-snapshot: lake build が通らないので置き換えない"; return 0; }
  head="$(git -C "$root" rev-parse HEAD)"
  if [ -f "$out" ]; then
    cur="$(tar -xOf "$out" commit 2>/dev/null || true)"
    [ "$cur" != "$head" ] || { echo "lean-snapshot: 共有スナップショットはすでに $head"; return 0; }
    if [ -n "$cur" ] && git -C "$root" cat-file -e "$cur^{commit}" 2>/dev/null \
       && ! git -C "$root" merge-base --is-ancestor "$cur" HEAD; then
      echo "lean-snapshot: 共有スナップショット（$cur）のほうが新しいか別の系統なので置き換えない"; return 0
    fi
  fi
  pack "$out"
}

case "${1:-}" in
  publish) publish ;;
  pack) pack "${2:?出力先を渡す}" ;;
  unpack) unpack "${2:-}" ;;
  build) (cd "$lean_dir" && lake build) && pack "${2:?出力先を渡す}" ;;
  *) echo "使い方: $0 pack OUT | unpack [SRC] | build OUT" >&2; exit 2 ;;
esac
