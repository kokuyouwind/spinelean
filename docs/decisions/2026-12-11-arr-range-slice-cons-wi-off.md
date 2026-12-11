# 配列と Range の each_cons・each_slice に with_index(off)・each_with_index を重ねた Enumerator（2026-12-11）

## 背景

docs/decisions/2026-12-11-arr-range-slice-cons-wi0.md と docs/decisions/2026-12-11-arr-range-slice-cons-wi0-find.md で、配列・Range の
`each_cons(n)`・`each_slice(n)` に引数なしの `with_index` を重ねた Enumerator の述語と `find` を示した。番号を `off` から数える
`with_index(off)` と、`each_with_index` を重ねた形が残っていた。

## 決めたこと

意味論は変えていない。新しい補題のファイルも足していない。

- `arr_cons_wi_chunkStopsE` などは最初から番号の始まり `off` を引数に持つ。`with_index(off)` の Enumerator は `with_index_enumr`、
  `each_with_index` の Enumerator は `each_with_index_enumr` が作り、どちらも引数なしの `with_index`（`with_index_enumr_noarg`）と
  同じ形の状態（`EnumSt … (.sym "with_index") (.int off) 0 none`）になるので、引数なしの証明の `off` を差し替えるだけで済む
- `with_index(off)` の仕様は、ブロックに渡る番号を `off + i` で書く。前提に「`off` に要素の数までを足した整数がモードに収まること」を置く

仕様の例 `tests/programs/arr_range_slice_cons_wi_off.rb`（`Specs.ArrRangeSliceConsWiOff`）。どれもブロックは利用者の `break` で抜けてよい:

- `arr_cons_wio_any(a, n, o, t)`: `a.each_cons(n).with_index(o).any? { |w, i| break w[0] if w[0] > t; w[0] == i }`
- `arr_slice_ewi_find(a, n, t)`: `a.each_slice(n).each_with_index.find { |s, i| break nil if i > t; s[0] == i }`
- `range_cons_ewi_all(lo, hi, n, t, u)`: `(lo..hi).each_cons(n).each_with_index.all? { |w, i| break i if w[0] > t; i != u }`
- `range_slice_wio_count(lo, hi, n, o, t, u)`: `(lo..hi).each_slice(n).with_index(o).count { |s, i| break s[0] if s[0] > t; i < u }`

## Spinel との差

なし。CRuby・Spinel・意味論の出力は一致した。

## 次の候補

- `readPairs`（docs/decisions/2026-12-11-pair-read.md）を書き換えのない Hash の `find`（`ArrHashSliceConsFindBreak` など）に当てはめる
- `with_index(off)` の `find`（返す組の番号が `off + i`。`WiPairAt` を番号の値で一般化する）と `find_index`
