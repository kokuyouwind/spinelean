# 配列と Hash の each_slice・each_cons の Enumerator の all?・none? を利用者の break で抜ける例

docs/decisions/2026-12-11-arr-hash-slice-cons-all-none-break.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.ArrHashSliceConsAllNoneBreak.arr_cons_all_lt_call`** | 整数の配列 `ys` の `ys.each_cons(n).all? { \|w\| break w[0] if w[0] > t; w[0] < u }` は、止まる窓がなければ true、先に先頭が `t` より大きい窓に出会えばその先頭、先に先頭が `u` 以上の窓に出会えば false（`gtBrkVal`）。出力は変えない |
| **`Specs.ArrHashSliceConsAllNoneBreak.arr_slice_none_eq_call`** | 整数の配列 `ys` の `ys.each_slice(n).none? { \|s\| break s[0] if s[0] > t; s[0] == u }` は、区切りの先頭（`ys` の `i * n` 番目）について、止まる区切りがなければ true、先に `t` より大きい先頭に出会えばその先頭、先に `u` と等しい先頭に出会えば false（`gtBrkVal`）。出力は変えない |
| **`Specs.ArrHashSliceConsAllNoneBreak.hash_slice_none_break_add_call`** | 動いている `each` がない Hash の `r = h.each_slice(n).none? { \|s\| break nil if s[0][1] < 0; s[0][1] == u }; h[u] = 0; r` は、止まる区切りがなければ true、先に最初の組の値が負の区切りに出会えば nil、先に `u` と等しい区切りに出会えば false（`negNilVal`）を返し、Hash は `u` に 0 を足したものになる。`break` で抜けても RuntimeError にならない。出力は変えない |
| **`Specs.ArrHashSliceConsAllNoneBreak.hash_cons_all_break_add_call`** | 動いている `each` がない Hash の `r = h.each_cons(n).all? { \|w\| break nil if w[0][1] < 0; w[0][1] > k }; h[k] = 0; r` は、止まる窓がなければ true、先に最初の組の値が負の窓に出会えば nil、先に `k` 以下の窓に出会えば false（`negNilVal`）を返し、Hash は `k` に 0 を足したものになる。出力は変えない |

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/arr_hash_slice_cons_all_none_break.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
