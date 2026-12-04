#!/usr/bin/env bash
# 証明のルール（CLAUDE.md）の検査。
# 1. ソースの文字の検査: sorry / admit / axiom / native_decide / implemented_by / extern / unsafe を書いていないか
# 2. lean/Checks.lean の #print axioms（手で並べた定理）が、許可された公理だけに依存しているか
# 3. scripts/AxiomAudit.lean: lean/SpinelSem/ の全ファイルの全定数について、依存する公理と axiom・unsafe・opaque などを調べる
#    （1 は書き方しだいですり抜けられ、2 は並べ忘れた定理を見ないので、環境そのものを調べる）
set -euo pipefail
cd "$(dirname "$0")/../lean"

fail=0
# コメント行を除いたソースから禁止語を探す（Checks.lean 自体のコメントは対象外）。
# コメント行として除くのは、`--` で始まる行と、`/-` で始まってその行でコメントが終わらないか行末で終わる行だけ
# （`/- ... -/ theorem ...` のように、コメントの後ろにコードが続く行は調べる）
files=$(find SpinelSem SpinelSem.lean SpinelRun.lean Checks.lean -name '*.lean')
comment_line='^[^:]+:[0-9]+:\s*(--|/-([^-]|-[^/])*(-/\s*)?$)'
decl_mods='(@\[[^]]*\]\s*|private\s+|protected\s+|noncomputable\s+|nonrec\s+|unsafe\s+|partial\s+)*'
for pat in '\bsorry\b' '\badmit\b' "^\s*${decl_mods}axiom\b" '\bnative_decide\b' '\bimplemented_by\b' '\bextern\b' '\bunsafe\b'; do
  if grep -nE --exclude-dir=.lake "$pat" $files | grep -vE "$comment_line" ; then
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

# 全数検査: lean/SpinelSem/ の全ファイルのモジュール（ビルドしていないファイルがあれば読み込みで失敗する）
mods=$(find SpinelSem -name '*.lean' | sort | sed 's/\.lean$//; s#/#.#g')
audit=$(lake env lean --run ../scripts/AxiomAudit.lean SpinelSem $mods 2>&1) || {
  echo "$audit" >&2
  echo "check-proofs: 全数検査（scripts/AxiomAudit.lean）が通りません" >&2
  fail=1
}

if [ "$fail" -ne 0 ]; then exit 1; fi
echo "check-proofs: ok (#print axioms: ${theorems} 件。${audit})"
