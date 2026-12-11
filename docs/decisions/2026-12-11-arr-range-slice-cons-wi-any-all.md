# 配列・Range の each_cons・each_slice に番号を重ねた Enumerator の any?・all?・count の残りの組み合わせ（2026-12-11）

## 背景

docs/decisions/2026-12-11-arr-range-slice-cons-wi-none-all.md で、`all?`・`any?`・`none?` の値を `breakPredVal` に、`count` の値を
`breakCntVal` にまとめた。配列・Range の窓（`each_cons`）・区切り（`each_slice`）に `with_index(off)`・`each_with_index` を重ねた
Enumerator の述語と `count` には、まだ示していない組み合わせが残っていた。配列の区切りの `any?` と `count`、Range の窓の
`with_index(off)` の `any?`、Range の区切りの `each_with_index` の `all?` がそれにあたる。

## 決めたこと

意味論は変えていない。新しい補題のファイルも足していない。値は最初から `breakPredVal`・`breakCntVal` で書いた。

新しい仕様の例 `tests/programs/arr_range_slice_cons_wi_any_all.rb`（`Specs.ArrRangeSliceConsWiAnyAll`）。どれもブロックは利用者の
`break` で抜けてよい:

- `arr_slice_wio_any(a, n, o, t, u)`: `a.each_slice(n).with_index(o).any? { |s, i| break i if s[0] > t; i == u }`
- `range_cons_wio_any(lo, hi, n, o, t, u)`: `(lo..hi).each_cons(n).with_index(o).any? { |w, i| break w[0] if w[0] > t; i == u }`
- `arr_slice_ewi_count(a, n, t, u)`: `a.each_slice(n).each_with_index.count { |s, i| break i if s[0] > t; s[0] < u }`
- `range_slice_ewi_all(lo, hi, n, t, u)`: `(lo..hi).each_slice(n).each_with_index.all? { |s, i| break s[0] if s[0] > t; i != u }`

証明は、同じ形の既存の仕様（`Specs.ArrRangeSliceConsWiNoneAll`・`Specs.ArrRangeSliceConsWiCountNone`）を、メソッド名・`b0`・`stopT`・
窓と区切りの補題を置き換えて写した。

## Spinel との差

なし。CRuby・Spinel・意味論の出力は一致した。
