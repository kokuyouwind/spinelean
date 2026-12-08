# each_with_object の Enumerator に uniq・select を当てはめ、値を1つ渡す Enumerator の uniq の一般の仕様を足す

docs/decisions/2026-12-08-ewo-uniq-select.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_uniq_one`** | 受けた値をそのまま渡すメソッドを覚えた Enumerator（`ValsOther`）の `uniq { ... }` の一般の仕様。ブロックがどれも値を返せば、キーがはじめて出た位置の値の新しい配列を返し、例外で抜ければ同じ例外で止まる（`EnumrOneUniqLemmas.lean`） |
| `uniq_one_step` | `uniq` の本体のブロックの1回（`uniq_blk_step` に、ブロックの前後のヒープの書き換えの範囲を足した形） |
| `Specs.EwoUniqSelect.ewo_uniq_gt_call`・`range_ewo_uniq_call` | tests/programs/ewo_uniq_select.rb: 配列・Range の `each_with_object(k)` の Enumerator の `uniq { \|x, m\| x > m }.size` は `uniqByL (· > k)` の長さ |
| `Specs.EwoUniqSelect.ewo_select_gt_call`・`range_ewo_select_call` | 同: `select { \|x, m\| x > m }` は組の配列 `[x, k]` の番地を集めた新しい配列で、中身は順に `gtPairs xs k` |
| `Specs.EwoUniqSelect.range_each_uniq_call` | 同: `(lo..up).each.uniq { \|x\| x > k }.size`（`enumr_uniq_one` の当てはめ） |

## 主張の変更

変えていない（新しい補題だけ）。

## 意味論の範囲

変えていない。テストプログラム `ewo_uniq_select.rb` を足した。

## 信頼する基盤

変えていない。
