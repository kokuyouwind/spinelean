# 配列の each_cons・each_slice に with_index(off)・each_with_index を重ねた Enumerator の find_index と、find_index の値の定義の整理（2026-12-11）

## 背景

docs/decisions/2026-12-11-range-slice-cons-wi-off-index.md で、Range の窓・区切りに `with_index(off)`・`each_with_index` を重ねた
`find_index` を示し、その値を `breakIdxVal S brk hit` 1つで書いた。配列の窓に `with_index(off)`・`each_with_index` を重ねた形と、
配列の区切りに `each_with_index` を重ねた形の `find_index` が残っていた。また、前の段階の `find_index` の仕様は、値を仕様ごとに
`sliceIdxValO`・`consIdxVal` のような定義で書いていた。

## 決めたこと

意味論は変えていない。新しい補題のファイルも足していない。

- `breakIdxVal` を `Specs.RangeSliceConsWiOffIndex` から、`firstStopVal` と同じ `Specs.EnumrAllNoneBreak` に移した。`break` に渡す値を
  引数 `bv`（既定は `fun _ => .nil`）にして、`break w[0]` のように値を返す形も書けるようにした。`breakIdxVal_brk` の結論は `bv i`
- 前の段階の `find_index` の値の定義7つ（`RangeEwiFindIndexBreak` の `consIdxVal`・`sliceIdxVal`・`atLeastVal`・`wiIdxVal`、
  `ArrRangeSliceConsWiOffFind` の `sliceIdxValO`、`ArrHashSliceConsCountIndexBreak` の `gtIdxVal`、`ArrRangeSliceConsWi0` の
  `sliceIdxVal`）を消して、仕様の主張を `breakIdxVal` で書き直した。値は書き直す前と等しい（下の「主張の書き換え」）。
  証明は `firstStopVal_of_some` で開く代わりに `breakIdxVal_none`・`breakIdxVal_hit`・`breakIdxVal_brk` で値を決める
- 新しい仕様の証明は `Specs.RangeSliceConsWiOffIndex` の Range 版を、Range から配列への置き換え（`arr_each_cons_enumr`・
  `arr_cons_wi_chunkStopsE`・`arrIndex_window_zero` など、`arr_cons_wio_find_call` と同じ部品）を python で機械的に当てて写した

仕様の例 `tests/programs/arr_slice_cons_ewi_index.rb`（`Specs.ArrSliceConsEwiIndex`）。どれもブロックは利用者の `break` で抜けてよい:

- `arr_cons_wio_index(a, n, o, t, u)`: `a.each_cons(n).with_index(o).find_index { |w, i| break nil if w[0] > t; i >= u }`
- `arr_cons_ewi_index(a, n, t, u)`: `a.each_cons(n).each_with_index.find_index { |w, i| break nil if i > t; w[0] == u }`
- `arr_slice_ewi_index(a, n, t, u)`: `a.each_slice(n).each_with_index.find_index { |s, i| break nil if s[0] > t; i == u }`

## 主張の書き換え

7つの仕様の主張で、消した定義を `breakIdxVal` の式に置き換えた。たとえば `consIdxVal lo hi K t u`
（`firstStopVal S (consIdxStop lo t u) .nil (fun j => if lo + j > t then .int (lo + j) else .int j)`）は
`breakIdxVal S (fun j => decide (lo + j > t)) (fun j => decide (lo + j = u)) (fun j => .int (lo + j))` にした。
古い定義を書き出した式と新しい式が等しいことは、7つとも `simp [breakIdxVal]` で確かめた（作業中の別ファイルで確認。古い定義は消したので
リポジトリには残していない）。弱めても強めてもいない同値な書き換え。

## Spinel との差

なし。CRuby・Spinel・意味論の出力は一致した。

## 次の候補

- `with_index(off)` の `count`・`none?` の残り（配列・Range の窓・区切り）
- `gtBrkVal`・`negNilVal` など `all?`・`any?` の値の定義も、`breakIdxVal` と同じように共通の定義にまとめる
