# 乱数は、どの値が出ても同じ結果になる使い方だけを読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-random-uses.md](../../decisions/2026-12-25-random-uses.md)。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。`rand(2) > 5`・`xs.shuffle.sort` のように、どの値が出ても結果が同じ使い方を読めるようになった。

## 信頼する基盤

`harness/source_rewrite_random.rb`: 「どの値が出ても同じ」は Lean の定理ではなく、書き換えの判定。出うる値の範囲の表が、CRuby と Spinel の
`rand` に合っていることを前提にする。

確かめているのは `harness/random_use_check.rb`（`make check` の `random-use-check`）。CRuby は毎回違う種で動く。
