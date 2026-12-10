# 段階203: 終わりのない Range の繰り返しが終わらない仕様

docs/decisions/2026-12-11-endless-range-fuel.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`each_endless_outOfFuel`** | `(a..).each { ... }` は、上限より前のどの回でもブロックが `[a + i]` を受けて成功すれば、上限で尽きる（`.outOfFuel`） |
| **`infStepO_outOfFuel`** | `infStepO`（`(a..).step(d)`・`(..b).reverse_each`・`a.step(nil, d)` の本体）は、幅が 0 でなく、`a`・`d` と上限より前の値が Fixnum に収まり、上限より前のどの回でもブロックが成功すれば、上限で尽きる |
| **`infStepO_breaks`** | `infStepO` のブロックが `N` 回目までに `break v` で抜ければ `v` を返す（`inf_step_breaks` の一般の形） |
| `blockSendO_endless_step`・`blockSendO_beginless_reverse_each` | `(a..).step(d)` と `(..b).reverse_each` の呼び出しを `infStepO` に開く |
| **`Specs.EndlessRangeHit.count_to_call`・`count_to_outOfFuel`** | `count_to(a, m)`（`(a..).each { \|i\| c += 1; break if i == m }; c`）は、`a ≤ m` なら `m - a + 1` を返し、`m < a` ならどの上限でも尽きる（`tests/programs/endless_range_hit.rb`） |
| **`Specs.EndlessRangeHit.count_down_to_call`・`count_down_to_outOfFuel`** | `count_down_to(b, m)`（`(..b).reverse_each` 版）は、`m ≤ b` なら `b - m + 1` を返し、`b < m` ならどの上限でも尽きる（値が Fixnum に収まる前提） |
| **`Specs.EndlessRangeHit.step_hits_call`・`step_hits_outOfFuel`・`step_hits_past_outOfFuel`** | `step_hits(a, d, m)`（`(a..).step(d)` 版）は、`d ≠ 0` で `a + n * d = m` なら `n + 1` を返し、上限より前のどの値も `m` でなければどの上限でも尽きる（`0 < d` で `m < a` はその系） |
| `Specs.EndlessRangeHit.hit_blk`・`fix_between` | 仕様の補題（共通のブロックの1回、両端が Fixnum ならあいだの値も Fixnum） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/endless_range_hit.rb` を足した（CRuby・Spinel・意味論が一致）。

## 信頼する基盤

変更なし。
