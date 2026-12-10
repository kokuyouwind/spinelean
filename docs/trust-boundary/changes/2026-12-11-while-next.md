# 段階206: while の中の next の仕様

docs/decisions/2026-12-11-while-next.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`whileLoop_of_inv_next`**・`whileM_inv_next_eq` | while の本体の1回が成功するか `next` で抜けて不変条件を保ち減っていく量が減るか、`break w` で抜けて `Q w` が成り立ち、条件が偽なら `Q nil` が成り立つなら、while は値 `w` で終わり `Q w` が成り立つ |
| **`Specs.WhileNext.odd_sum_call`** | `odd_sum(n)`（偶数を `next` で飛ばして奇数を足す）は `((n + 1) / 2)^2` を返す（`tests/programs/while_next.rb`） |
| **`Specs.WhileNext.first_multiple_call`** | `first_multiple(n, d)`（倍数でない数を `next` で飛ばし、最初の倍数で `break`）は `0 < d` なら `d ≤ n` のとき `d`、ほかは `nil` を返す |
| `Specs.WhileNext.sum_cond`・`sum_step`・`mult_cond`・`mult_step`・`oddSum_even`・`oddSum_odd`・`oddSum_le` | 仕様の補題（条件と本体の1回、奇数の和） |

## 主張の変更

凍結した主張も、既存の補題の主張も変えていない（新しい補題を足しただけ）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/while_next.rb` を足した（CRuby・Spinel・意味論が一致）。

## 信頼する基盤

変更なし。
