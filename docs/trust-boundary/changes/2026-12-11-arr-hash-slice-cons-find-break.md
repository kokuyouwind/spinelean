# 配列と Hash の each_slice・each_cons の Enumerator の find を利用者の break で抜ける例

docs/decisions/2026-12-11-arr-hash-slice-cons-find-break.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.ArrHashSliceConsFindBreak.arr_cons_find_gt_call`** | 整数の配列 `ys` の `ys.each_cons(n).find { \|w\| break nil if w[0] < 0; w[0] > t }` は、止まる窓がないか先に先頭が負の窓に出会えば nil、先に先頭が `t` より大きい `i` 番目の窓に出会えば中身が `(ys.drop i).take n` の配列への参照。出力は変えない |
| **`Specs.ArrHashSliceConsFindBreak.arr_slice_find_eq_call`** | 整数の配列 `ys` の `ys.each_slice(n).find { \|s\| break nil if s[0] < 0; s[0] == u }` は、止まる区切りがないか先に先頭が負の区切りに出会えば nil、先に先頭が `u` と等しい `i` 番目の区切りに出会えば中身が `sliceAt ys n i` の配列への参照。出力は変えない |
| **`Specs.ArrHashSliceConsFindBreak.hash_cons_find_break_add_call`** | 動いている `each` がない Hash の `r = h.each_cons(n).find { \|w\| break nil if w[0][1] < 0; w[0][1] > k }; h[k] = 0; r` は、上と同じ場合分けで nil か `i` 番目の窓（`assocConsR`）を返し、Hash は `k` に 0 を足したものになる。`break` で抜けても RuntimeError にならない。出力は変えない |
| `Specs.ArrHashSliceConsFindBreak.assocConsR_upd` | 書き換えてよい番地がどれも窓の番地の下限より前なら、`assocConsR` の窓は書き換えのあとも同じ |

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/arr_hash_slice_cons_find_break.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
