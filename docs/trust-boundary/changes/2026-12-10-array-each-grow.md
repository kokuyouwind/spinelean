# 段階199: 受け手の配列を伸ばし続ける Array#each・each_cons が終わらない仕様

docs/decisions/2026-12-10-array-each-grow.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`each_arr_outOfFuel`**・`blockLoop_arr_outOfFuel` | 上限より前のどの回でも、いまの配列に `i` 番目があってブロックが成功すれば、組み込みの `Array#each` は上限で尽きる（`.outOfFuel`） |
| **`arr_each_cons_outOfFuel`** | 配列の `each_cons(n)` で、読む要素の列 `F`（上限以上の長さ）のどの窓でも利用者のブロックが成功すれば、呼び出しは上限で尽きる |
| `cons_blk_runEFHN`・`cons_blk_runEFN`・`cons_blk_stepBN` | 窓を組み立てるブロックの1回ぶんの、上限の前提を `min n ys.length < c.fuel` にした形。元の `cons_blk_runEFH`・`cons_blk_runEF`・`cons_blk_stepB` はその系 |
| **`Specs.ArrayEachGrow.echo_upto_call`** | `echo_upto(xs, m)`（`xs.each { \|x\| c += 1; xs << x if xs.size < m }` のあと `c`）は、`0 < L ≤ m` なら `m` を返し、配列をはじめの要素の繰り返し `cycleTo xs m` にする（`tests/programs/array_each_grow.rb`） |
| **`Specs.ArrayEachGrow.echo_forever_outOfFuel`** | 空でない配列で `echo_forever(xs)`（`xs.each { \|x\| c += 1; xs << x }`）はどの上限（`c.fuel < 2^62`）でも `.outOfFuel` |
| **`Specs.ArrayEachGrow.cons_forever_outOfFuel`** | `0 < k ≤ L` の配列で `cons_forever(xs, k)`（`xs.each_cons(k) { \|w\| xs << w[0] }`）はどの上限（`k < c.fuel`）でも `.outOfFuel` |
| `Specs.ArrayEachGrow.cycleTo_getElem?`・`cycleTo_succ` | 仕様の補題（繰り返した列の `j` 番目、1つ伸ばした列） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない（`cons_blk_runEFH`・`cons_blk_runEF`・`cons_blk_stepB` は前提を緩めた形の系として、主張は前のまま）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/array_each_grow.rb` を足した（CRuby・Spinel・意味論が一致）。

## 信頼する基盤

変更なし。
