# 起動を使い回しても結果が同じになるようにする

docs/decisions/2026-12-25-warm-same-results.md

## 主張の変更

変えていない。Lean のファイルは触っていない。

## 信頼する基盤

- `harness/warm.rb`: 使い回すと結果が変わる書き方（backtrace、`#!` の行、メソッドや定数の一覧）を1本ずつ起動に戻し、`$?`・ロケール・作業フォルダが
  1本ずつ起動したときと同じになるように直した。同じ結果になることは `warm-check` と、main で1日1回の `WARM=0 make check` で確かめる
- `harness/time_limit.rb`: CPU 時間の上限で止まったプログラムを、時間切れとして扱う
