# 配列・Range の each_cons・each_slice に番号を重ねた Enumerator の残りの組み合わせと、all?・any?・none?・count の値の定義の整理（2026-12-11）

## 背景

docs/decisions/2026-12-11-arr-range-slice-cons-wi-count-none.md までで、配列・Range の窓（`each_cons`）・区切り（`each_slice`）に
`with_index(off)`・`each_with_index` を重ねた Enumerator の述語と `count` をいくつか示した。区切りに `with_index(off)` を重ねた `none?`、
配列の窓に `each_with_index` を重ねた `count`、配列の窓の `all?` はまだなかった。

また、`all?`・`any?`・`none?`・`count` を利用者の `break` で抜ける仕様の値は、仕様ごとに `gtBrkVal`・`negNilVal`・`consAnyVal` のような
定義を作っていた（21個）。どれも `firstStopVal` の同じ形で、違うのは止まる条件と `break` に渡す値だけだった。`find_index` の値は
docs/decisions/2026-12-11-arr-slice-cons-ewi-index.md で `breakIdxVal` にまとめてある。

## 決めたこと

意味論は変えていない。新しい補題のファイルも足していない。

値の定義を2つにまとめた:

- `Specs.EnumrAllNoneBreak.breakPredVal S brk hit dflt bv`: ブロックが `break v if brk; …` の形の `all?`・`any?`・`none?` の値。
  先頭から見て `brk` か `hit`（述語が止まる位置。`all?` ならブロックが偽、`any?`・`none?` なら真）が真になる最初の位置がなければ `dflt`、
  `brk` が真なら `bv j`、そうでなければ `!dflt`。等式 `breakPredVal_none`・`breakPredVal_hit`・`breakPredVal_brk` を添えた
- `Specs.ArrHashSliceConsCountIndexBreak.breakCntVal S brk hit bv`: `count` の値。`brk` が真になる最初の位置があれば `bv j`、なければ
  `hit` が真の位置の数（`cntPos`）

古い定義21個を消し、それを使っていた仕様の主張を、等しい `breakPredVal`・`breakCntVal` の式に書き換えた。古い定義の式と新しい式が
等しいことは、すべての引数について Lean で確かめた（`simp only [古い定義, breakPredVal]` のあと、関数の外延性と `simp`）。

新しい仕様の例 `tests/programs/arr_range_slice_cons_wi_none_all.rb`（`Specs.ArrRangeSliceConsWiNoneAll`）。どれもブロックは利用者の
`break` で抜けてよい。値は最初から `breakPredVal`・`breakCntVal` で書いた:

- `arr_slice_wio_none(a, n, o, t, u)`: `a.each_slice(n).with_index(o).none? { |s, i| break i if s[0] > t; i == u }`
- `range_slice_wio_none(lo, hi, n, o, t, u)`: `(lo..hi).each_slice(n).with_index(o).none? { |s, i| break s[0] if s[0] > t; i == u }`
- `arr_cons_ewi_count(a, n, t, u)`: `a.each_cons(n).each_with_index.count { |w, i| break i if w[0] > t; w[0] < u }`
- `arr_cons_wio_all(a, n, o, t, u)`: `a.each_cons(n).with_index(o).all? { |w, i| break w[0] if w[0] > t; i != u }`

## Spinel との差

なし。CRuby・Spinel・意味論の出力は一致した。
