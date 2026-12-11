# Range の each_slice・each_cons と、each_with_index・with_index の Enumerator の find_index を利用者の break で抜ける例

docs/decisions/2026-12-11-range-ewi-find-index-break.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_find_index_twoTXB`** | 値を2つ渡す Enumerator（`ValsTwo`）の `find_index { ... }` の一般の仕様。`%each_pack` が `ChunkStopsETX` の形で2要素の配列を `n` 個渡すとき、分けて `yield(x0, x1)` でブロックに渡し、見つからなければ nil、`i` 番目で見つかれば `i`、利用者のブロックの `break`・例外ならメソッドも同じ形で止まる（前提は `n` までの整数がモードに収まること） |
| **`Specs.RangeEwiFindIndexBreak.range_cons_index_eq_call`** | `(lo..hi).each_cons(n).find_index { \|w\| break w[0] if w[0] > t; w[0] == u }` は、止まる窓がなければ nil、先に先頭が `t` より大きい窓に出会えばその先頭、先に先頭が `u` と等しい窓（`j` 番目）に出会えば `j`（`consIdxVal`）。出力は変えない |
| **`Specs.RangeEwiFindIndexBreak.range_slice_index_eq_call`** | `(lo..hi).each_slice(n).find_index { \|s\| break nil if s[0] > t; s[0] == u }` は、止まる区切りがないか先に先頭が `t` より大きい区切りに出会えば nil、先に先頭が `u` と等しい区切り（`j` 番目）に出会えば `j`（`sliceIdxVal`）。出力は変えない |
| **`Specs.RangeEwiFindIndexBreak.ewi_index_at_least_call`** | 整数の配列 `xs` の `xs.each_with_index.find_index { \|x, i\| break x if x < 0; x >= t }` は、止まる位置がなければ nil、先に負の要素に出会えばその要素、先に `t` 以上の要素（`j` 番目）に出会えば `j`（`atLeastVal`）。出力は変えない |
| **`Specs.RangeEwiFindIndexBreak.range_wi_index_eq_call`** | `(lo..hi).each.with_index(1).find_index { \|x, i\| break nil if i > t; x == u }` は、番号が `t` より大きくなる前に `u` と等しい要素（`j` 番目）に出会えば `j`、そうでなければ nil（`wiIdxVal`）。出力は変えない |

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/range_ewi_find_index_break.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
