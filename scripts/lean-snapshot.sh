#!/usr/bin/env bash
# lake build の成果物（lean/.lake/build）の使い回し（docs/decisions/2026-12-08-lean-snapshot.md、2026-12-11-lean-snapshot-split.md）。
#   pack ROOT     … ビルド済みの lean/.lake/build を置き場所 ROOT（ディレクトリ）に分割して書く
#   unpack [SRC]  … lean/.lake/build が空のときだけ、SRC（置き場所か旧形式の .tar.gz。既定は $SPINELEAN_LEAN_SNAPSHOT、なければ下の候補で新しいもの）から展開する
#   publish       … マージ後の main の成果物で共有フォルダのスナップショットを置き換える（下の publish を参照）
#   build ROOT    … lake build をして pack する（クラウド環境のセットアップスクリプトが main で呼ぶ）
# 展開した成果物が古くても安全: lake はソースと依存の内容のハッシュで再ビルドの要否を決めるので、
# 変わったファイルとその依存先だけが作り直される。スナップショットがない・版が違う・読めないときは、いつもどおり全部ビルドする。
#
# 置き場所 ROOT の形（共有フォルダは1ファイル 500 MiB までなので、圧縮した成果物を分けて置く）:
#   ROOT/current                 … いま使うスナップショットのディレクトリ名（1行）。書き込みの最後に mv で入れ替える
#   ROOT/<名前>/lean-toolchain   … 作ったときの Lean の版
#   ROOT/<名前>/commit           … 作ったときのコミット
#   ROOT/<名前>/build.tar.gz.NNN … lean/.lake を tar・gzip したものを part_size ごとに分けたもの（名前の順につなぐ）
# 旧形式（1つの .tar.gz に lean-toolchain・commit・build.tar.gz を入れたもの）も読める（2026-12-11 より前に作った環境のため）。
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
lean_dir="$root/lean"
build_dir="$lean_dir/.lake/build"
part_size=256M
# 置き場所: プロジェクトの共有フォルダ（マージしたスレッドと毎朝の定期実行が作り直す）と、環境の中（セットアップスクリプトが作る）
shared_root="${SPINELEAN_SHARED_SNAPSHOT:-/mnt/project-files/lean-snapshot}"
env_root=/opt/spinelean/lean-snapshot
legacy_snapshots=("$shared_root/lean-snapshot.tar.gz" /opt/spinelean/lean-snapshot.tar.gz)

# 置き場所の「いつ書いたか」を表すファイル（新形式は current、旧形式はファイルそのもの）
marker() { if [ -d "$1" ]; then echo "$1/current"; else echo "$1"; fi; }

# 候補のうち、あるもので最後に書かれたもの
default_src() {
  [ -n "${SPINELEAN_LEAN_SNAPSHOT:-}" ] && { echo "$SPINELEAN_LEAN_SNAPSHOT"; return; }
  local best="" c
  for c in "$shared_root" "$env_root" "${legacy_snapshots[@]}"; do
    [ -f "$(marker "$c")" ] || continue
    if [ -z "$best" ] || [ "$(marker "$c")" -nt "$(marker "$best")" ]; then best="$c"; fi
  done
  echo "${best:-$shared_root}"
}

# スナップショットを使ってよい条件: Lean の版（lean-toolchain）が同じこと
toolchain() { cat "$lean_dir/lean-toolchain"; }

# 置き場所 SRC のスナップショットの作成コミット（読めなければ空）
snapshot_commit() {
  local src="$1"
  if [ -d "$src" ]; then
    cat "$src/$(cat "$src/current" 2>/dev/null)/commit" 2>/dev/null || true
  else
    tar -xOf "$src" commit 2>/dev/null || true
  fi
}

pack() {
  local out="$1" name tmp old
  [ -d "$build_dir/lib" ] || { echo "lean-snapshot: $build_dir/lib がない。先に lake build する" >&2; exit 1; }
  mkdir -p "$out"
  name="$(git -C "$root" rev-parse --short=12 HEAD 2>/dev/null || echo unknown)-$(date +%Y%m%d%H%M%S)-$$"
  tmp="$out/.part-$name"
  mkdir "$tmp"
  toolchain > "$tmp/lean-toolchain"
  git -C "$root" rev-parse HEAD > "$tmp/commit" 2>/dev/null || echo unknown > "$tmp/commit"
  # gzip -6: -3 では 1ファイルの上限を越えた頃の値。-9 は数 % しか縮まず7分かかる
  tar -C "$lean_dir/.lake" -cf - build | gzip -6 | split -b "$part_size" -d -a 3 - "$tmp/build.tar.gz."
  mv "$tmp" "$out/$name"
  echo "$name" > "$out/.current-$$"
  mv "$out/.current-$$" "$out/current"
  # 古いスナップショットを消す。書きかけ（.part-*）はほかの書き手のものなので残す。
  # 消したものをちょうど読んでいた展開は失敗するが、unpack はそのとき全部ビルドに回る
  for old in "$out"/*/; do
    old="${old%/}"
    [ "$(basename "$old")" = "$name" ] || rm -rf "$old"
  done
  echo "lean-snapshot: packed $(du -sh "$out/$name" | cut -f1)（$(ls "$out/$name" | grep -c '^build\.tar\.gz\.') 個に分割） -> $out/$name"
}

# 展開に失敗したら（読んでいる途中で消されたなど）、途中まで書いた成果物を消して全部ビルドに回す
unpack() {
  local src="${1:-$(default_src)}" snap tc commit
  if [ -d "$build_dir/lib" ] && [ -n "$(ls -A "$build_dir/lib" 2>/dev/null)" ]; then
    echo "lean-snapshot: $build_dir は空でないので展開しない"; return 0
  fi
  if [ ! -f "$(marker "$src")" ]; then
    echo "lean-snapshot: $src にスナップショットがないので全部ビルドする"; return 0
  fi
  mkdir -p "$lean_dir/.lake"
  if [ -d "$src" ]; then
    snap="$src/$(cat "$src/current")"
    tc="$(cat "$snap/lean-toolchain" 2>/dev/null || true)"
    commit="$(cat "$snap/commit" 2>/dev/null || true)"
    if [ "$tc" != "$(toolchain)" ]; then
      echo "lean-snapshot: lean-toolchain が違う（${tc:-読めない} と $(toolchain)）ので使わない"; return 0
    fi
    if ! cat "$snap"/build.tar.gz.* | tar -C "$lean_dir/.lake" -xzf -; then
      rm -rf "$build_dir"
      echo "lean-snapshot: $snap を展開できなかった（途中で置き換わったなど）ので全部ビルドする"; return 0
    fi
  else
    local tmp
    tmp="$(mktemp -d)"
    trap 'rm -rf "$tmp"' RETURN
    tar -C "$tmp" -xf "$src"
    tc="$(cat "$tmp/lean-toolchain")"
    commit="$(cat "$tmp/commit")"
    if [ "$tc" != "$(toolchain)" ]; then
      echo "lean-snapshot: lean-toolchain が違う（$tc と $(toolchain)）ので使わない"; return 0
    fi
    if ! tar -C "$lean_dir/.lake" -xzf "$tmp/build.tar.gz"; then
      rm -rf "$build_dir"
      echo "lean-snapshot: $src を展開できなかったので全部ビルドする"; return 0
    fi
  fi
  echo "lean-snapshot: 展開した（$src、作成時のコミット $commit）"
}

# マージしたスレッドの作業コピー（main を取り込んだあと）と、毎朝の定期実行（origin/main を checkout したもの）で呼ぶ。
# 次の3つを満たすときだけ共有フォルダを置き換える。満たさなければ何もせず 0 で終わる。
#   - lean/ に未コミットの変更がなく、HEAD が origin/main に含まれる（main の状態そのもの）
#   - lake build が通る（成果物が HEAD に追いついている。直前に取り込んだ分の作り直しはここで済ませる）
#   - いまの共有スナップショットの作成コミットが HEAD の祖先（同じ・古いものだけを新しくする。並行するスレッドで新旧が逆転しない）
# 書き込みは別のディレクトリに書いてから current を mv で入れ替えるので、読む側は書きかけを見ない。
publish() {
  local out="$shared_root" cur head legacy="$shared_root/lean-snapshot.tar.gz"
  git -C "$root" fetch -q origin main || { echo "lean-snapshot: git fetch に失敗したので置き換えない"; return 0; }
  [ -z "$(git -C "$root" status --porcelain -- lean)" ] || { echo "lean-snapshot: lean/ に未コミットの変更があるので置き換えない"; return 0; }
  git -C "$root" merge-base --is-ancestor HEAD origin/main || { echo "lean-snapshot: HEAD は main の状態ではないので置き換えない（main を取り込んでマージ済みにしてから）"; return 0; }
  (cd "$lean_dir" && lake build) || { echo "lean-snapshot: lake build が通らないので置き換えない"; return 0; }
  head="$(git -C "$root" rev-parse HEAD)"
  if [ -f "$out/current" ]; then cur="$(snapshot_commit "$out")"; else cur="$(snapshot_commit "$legacy")"; fi
  [ "$cur" != "$head" ] || { echo "lean-snapshot: 共有スナップショットはすでに $head"; return 0; }
  if [ -n "$cur" ] && git -C "$root" cat-file -e "$cur^{commit}" 2>/dev/null \
     && ! git -C "$root" merge-base --is-ancestor "$cur" HEAD; then
    echo "lean-snapshot: 共有スナップショット（$cur）のほうが新しいか別の系統なので置き換えない"; return 0
  fi
  pack "$out"
  # 旧形式は新形式を書いたあとは使われない（default_src は新しいほうを選ぶ）ので消す
  rm -f "$legacy"
}

case "${1:-}" in
  publish) publish ;;
  pack) pack "${2:-$env_root}" ;;
  unpack) unpack "${2:-}" ;;
  build) (cd "$lean_dir" && lake build) && pack "${2:-$env_root}" ;;
  *) echo "使い方: $0 pack [ROOT] | unpack [SRC] | build [ROOT] | publish" >&2; exit 2 ;;
esac
