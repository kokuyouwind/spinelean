# 配列と Hash の each_slice・each_cons の Enumerator の any? と、Hash の each_slice の find を利用者の break で抜ける例

docs/decisions/2026-12-11-arr-hash-slice-cons-any-break.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.ArrHashSliceConsAnyBreak.arr_cons_any_eq_call`** | 整数の配列 `ys` の `ys.each_cons(n).any? { \|w\| break w[0] if w[0] > t; w[0] == u }` は、止まる窓がなければ false、先に先頭が `t` より大きい窓に出会えばその先頭、先に先頭が `u` と等しい窓に出会えば true（`gtEqVal`）。出力は変えない |
| **`Specs.ArrHashSliceConsAnyBreak.arr_slice_any_eq_call`** | 整数の配列 `ys` の `ys.each_slice(n).any? { \|s\| break s[0] if s[0] > t; s[0] == u }` は、区切りの先頭（`ys` の `i * n` 番目）について上と同じ値（`gtEqVal`）。出力は変えない |
| **`Specs.ArrHashSliceConsAnyBreak.hash_slice_find_break_add_call`** | 動いている `each` がない Hash の `r = h.each_slice(n).find { \|s\| break nil if s[0][1] < 0; s[0][1] > k }; h[k] = 0; r` は、止まる区切りがないか先に最初の組の値が負の区切りに出会えば nil、先に最初の組の値が `k` より大きい `i` 番目の区切りに出会えばその区切り（`assocSliceR`）を返し、Hash は `k` に 0 を足したものになる。`break` で抜けても RuntimeError にならない。出力は変えない |
| **`Specs.ArrHashSliceConsAnyBreak.hash_cons_any_break_add_call`** | 動いている `each` がない Hash の `r = h.each_cons(n).any? { \|w\| break false if w[0][1] < 0; w[0][1] == u }; h[u] = 0; r` は、最初の組の値が負か `u` と等しい窓のうち最初のものが `u` と等しければ true、そうでなければ false（`negEqVal`）を返し、Hash は `u` に 0 を足したものになる。出力は変えない |
| `Specs.ArrHashSliceConsAnyBreak.assocSliceR_upd` | 書き換えてよい番地がどれも区切りの番地の下限より前なら、`assocSliceR` の区切りは書き換えのあとも同じ |

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/arr_hash_slice_cons_any_break.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
