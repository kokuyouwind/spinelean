# 配列と Hash の each_slice・each_cons の Enumerator の find_index・count と、Hash の each_slice の any? を利用者の break で抜ける例

docs/decisions/2026-12-11-arr-hash-slice-cons-count-index-break.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_find_index_TXB`** | 値を1つ渡す Enumerator の `find_index { ... }` の一般の仕様。`%each_pack` が `ChunkStopsETX` の形で `n` 個の値を渡すとき、見つからなければ nil、`i` 番目で見つかれば `i`、利用者のブロックの `break`・例外ならメソッドも同じ形で止まる（前提は `n` までの整数がモードに収まること） |
| `builtinEnumTarget_enumrFindIndex` | `Enumerator#find_index` のブロックつきの呼び出しの本体 |
| **`Specs.ArrHashSliceConsCountIndexBreak.arr_cons_index_eq_call`** | 整数の配列 `ys` の `ys.each_cons(n).find_index { \|w\| break w[0] if w[0] > t; w[0] == u }` は、止まる窓がなければ nil、先に先頭が `t` より大きい窓に出会えばその先頭、先に先頭が `u` と等しい窓（`j` 番目）に出会えば `j`（`gtIdxVal`）。出力は変えない |
| **`Specs.ArrHashSliceConsCountIndexBreak.arr_slice_count_lt_call`** | 整数の配列 `ys` の `ys.each_slice(n).count { \|s\| break s[0] if s[0] > t; s[0] < u }` は、先頭が `t` より大きい区切りがなければ先頭が `u` より小さい区切りの数、あれば最初のその先頭（`gtCntVal`）。出力は変えない |
| **`Specs.ArrHashSliceConsCountIndexBreak.hash_slice_any_break_add_call`** | 動いている `each` がない Hash の `r = h.each_slice(n).any? { \|s\| break nil if s[0][1] < 0; s[0][1] == u }; h[u] = 0; r` は、止まる区切りがなければ false、先に最初の組の値が負の区切りに出会えば nil、先に `u` と等しい区切りに出会えば true（`negNilAnyVal`）を返し、Hash は `u` に 0 を足したものになる。出力は変えない |
| **`Specs.ArrHashSliceConsCountIndexBreak.hash_cons_count_break_add_call`** | 動いている `each` がない Hash の `r = h.each_cons(n).count { \|w\| break nil if w[0][1] < 0; w[0][1] > k }; h[k] = 0; r` は、最初の組の値が負の窓がなければ最初の組の値が `k` より大きい窓の数、あれば nil（`negCntVal`）を返し、Hash は `k` に 0 を足したものになる。出力は変えない |

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/arr_hash_slice_cons_count_index_break.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
