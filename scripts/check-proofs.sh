#!/usr/bin/env bash
# 証明のルール（CLAUDE.md）の検査。
# 1. ソースの文字の検査: sorry / admit / axiom / native_decide / implemented_by / extern / unsafe を書いていないか
# 2. scripts/AxiomAudit.lean: lean/SpinelSem/ の全ファイルの全定数について、依存する公理と axiom・unsafe・opaque などを調べ、
#    凍結した主張（Correct.lean）のそれぞれに定理があることを確かめる（1 は書き方しだいですり抜けられるので、環境そのものを調べる）
# 手で並べた定理の一覧（lean/Checks.lean の #print axioms）は 2026-12-04 にやめた（docs/decisions/2026-12-04-remove-checks-lean.md）
set -euo pipefail
cd "$(dirname "$0")/../lean"

fail=0
# コメント行を除いたソースから禁止語を探す。
# コメント行として除くのは、`--` で始まる行と、`/-` で始まってその行でコメントが終わらないか行末で終わる行だけ
# （`/- ... -/ theorem ...` のように、コメントの後ろにコードが続く行は調べる）
files=$(find SpinelSem SpinelSem.lean SpinelRun.lean SpinelRunOnly.lean SpinelDecode.lean SpinelJson.lean -name '*.lean')
comment_line='^[^:]+:[0-9]+:\s*(--|/-([^-]|-[^/])*(-/\s*)?$)'
decl_mods='(@\[[^]]*\]\s*|private\s+|protected\s+|noncomputable\s+|nonrec\s+|unsafe\s+|partial\s+)*'
for pat in '\bsorry\b' '\badmit\b' "^\s*${decl_mods}axiom\b" '\bnative_decide\b' '\bimplemented_by\b' '\bextern\b' '\bunsafe\b'; do
  if grep -nE --exclude-dir=.lake "$pat" $files | grep -vE "$comment_line" ; then
    echo "check-proofs: 禁止パターンが見つかりました: $pat" >&2
    fail=1
  fi
done

# 全数検査: lean/SpinelSem/ の全ファイルのモジュール（ビルドしていないファイルがあれば読み込みで失敗する）
mods=$(find SpinelSem -name '*.lean' | sort | sed 's/\.lean$//; s#/#.#g')
audit=$(lake env lean --run ../scripts/AxiomAudit.lean SpinelSem $mods 2>&1) || {
  echo "$audit" >&2
  echo "check-proofs: 全数検査（scripts/AxiomAudit.lean）が通りません" >&2
  fail=1
}

if [ "$fail" -ne 0 ]; then exit 1; fi
echo "check-proofs: ok (${audit})"
