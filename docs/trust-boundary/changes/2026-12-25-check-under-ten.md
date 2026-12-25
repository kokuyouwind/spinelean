# `make check` を検査を減らさずに10分以内にする

docs/decisions/2026-12-25-check-under-ten.md

## 主張の変更

変えていない。`lean/SpinelSem/` は触っていない。変えた Lean のファイルは、証明の外の `SpinelDecode.lean` と `SpinelRunOnly.lean` だけ。

## 信頼する基盤

- `harness/source_rewrite.rb`: 段の間で、読んだ木を使い回す。どの段が何を書き換えるかは変えていない。tests/programs と Spinel のテストの
  18,106 本で、AST が変わらないことを確かめた
- `harness/warm.rb`・`spinel-sem-run serve`: 差分テストは、起動したまま待たせた CRuby から fork したプロセスと、1つの `spinel-sem-run` で
  プログラムを順に動かす。1本ずつ起動したときと同じ結果になることを、新しく信頼する。同じにならないかもしれない書き方は文面で見分けて、
  1本ずつ起動する。`WARM=0` で全部を1本ずつにして比べられる
- 差分テストの時間切れは CPU 時間で決める。眠ったままのプログラムは、その4倍の経過時間で止める
