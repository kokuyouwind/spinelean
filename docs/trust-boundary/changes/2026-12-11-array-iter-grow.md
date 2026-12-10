# 段階200: 受け手の配列を伸ばし続ける map・select・inject などが終わらない仕様

docs/decisions/2026-12-11-array-iter-grow.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `blockLoop_outOfFuel` | 繰り返し `next` の一般の形。上限より前のどの回でも次の要素があってブロックが成功すれば、`blockLoop` は上限で尽きる |
| **`arr_iter_outOfFuel`** | 配列の `each`・`map`・`select`・`filter`・`reject`・`count`・`sum`（初期値あり・なし）は、上限まで `ArrGrowStep`（いまの配列に `i` 番目があってブロックが成功する）なら `.outOfFuel` |
| **`arr_ewi_outOfFuel`**・**`arr_ewo_outOfFuel`** | 同じことを `each_with_index`（ブロックに `[x, i]`）・`each_with_object(m)`（`[x, m]`）で言った形 |
| **`arr_inject_outOfFuel`**・`injLoop_arr_outOfFuel` | 同じことを `inject(init)`・`reduce(init)` で、累積値ごとの不変条件で言った形 |
| **`Specs.ArrayIterGrow.map_upto_call`** | `map_upto(xs, m)`（`xs.map { \|x\| xs << x if xs.size < m; x }`）は、`0 < L ≤ m` なら結果も `xs` も `cycleTo xs m`（`tests/programs/array_iter_grow.rb`） |
| **`Specs.ArrayIterGrow.map_forever_outOfFuel`**・`ewi_forever_outOfFuel`・`ewo_forever_outOfFuel`・`inject_forever_outOfFuel` | 空でない配列で、ブロックが受け手に1つ足し続ける `map`・`each_with_index`・`each_with_object`・`inject` はどの上限でも `.outOfFuel`（`inject` は `c.fuel < 2^62`） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/array_iter_grow.rb`（CRuby・Spinel・意味論が一致）と
`tests/programs/array_sum_grow.rb`（固定版の Spinel だけ違う。`# spinel-bug: reports/2026-12-11-array-sum-block-grow.md`）を足した。

## 信頼する基盤

変更なし。
