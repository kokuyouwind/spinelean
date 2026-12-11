# 配列と Range の each_cons・each_slice に引数なしの with_index を重ねた Enumerator（2026-12-11）

## 背景

引数を省いた `with_index` の Enumerator（`with_index_enumr_noarg`）は、docs/decisions/2026-12-11-hash-ewi-rewrite.md で Hash の
`each_cons(k)` に重ねた形だけを示した。配列と Range の `each_cons(n)`・`each_slice(n)` に `with_index` を重ねた Enumerator は、
`reverse_each` で回す形（`with_index(1)`）しか示していなかった。

## 決めたこと

意味論は変えていない。補題のファイル `SliceConsWiLemmas` を足した。

- `arr_cons_wi_chunkStopsE`・`arr_slice_wi_chunkStopsE`・`range_cons_wi_chunkStopsE`・`range_slice_wi_chunkStopsE`: 配列・Range の
  `each_cons(n)`・`each_slice(n)` の Enumerator の `with_index(off)` の Enumerator の `%each_pack` は、`i` 番目に組 `[窓・区切り, off + i]`
  を渡す（`ChunkStopsE`。ブロックは `break` か例外で抜けてよい）。既存の `wi_chunkStopsE` に `*_enumr_chunkStopsE` を重ねただけ。
  窓・区切りの値の関係 `eachConsRF`・`eachSliceRF` がヒープの末尾に足しても保たれること（`eachConsRF_mono`・`eachSliceRF_mono`）を足した
- 引数を省いた `with_index` は `with_index_enumr_noarg` で `off = 0` の Enumerator になるので、上の補題を `off := 0` で使う

仕様の例 `tests/programs/arr_range_slice_cons_wi0.rb`（`Specs.ArrRangeSliceConsWi0`）。どれもブロックは利用者の `break` で抜けてよい:

- `arr_cons_wi_any(a, n, t)`: `a.each_cons(n).with_index.any? { |w, i| break w[0] if w[0] > t; w[0] == i }`（`enumr_pred_twoTXB`）
- `arr_slice_wi_index(a, n, t)`: `a.each_slice(n).with_index.find_index { |s, i| break nil if i > t; s[0] == i }`（`enumr_find_index_twoTXB`）
- `range_cons_wi_all(lo, hi, n, t, u)`: `(lo..hi).each_cons(n).with_index.all? { |w, i| break i if w[0] > t; i != u }`（`enumr_pred_twoTXB`）
- `range_slice_wi_count(lo, hi, n, t, u)`: `(lo..hi).each_slice(n).with_index.count { |s, i| break s[0] if s[0] > t; i < u }`（`enumr_count_twoTX`）

組 `[x0, x1]` から番号 `x1 = off + i` と中の値 `x0` を取り出す `wiR_get` を仕様のファイルに置いた。

## Spinel との差

なし。CRuby・Spinel・意味論の出力は一致した。

## 次の候補

- 配列・Range の `each_cons`・`each_slice` に重ねた `with_index` の `find`（値は組の配列。`enumr_find_TXB` に `wiR` を入れる）
- `readPairs`（docs/decisions/2026-12-11-pair-read.md）を書き換えのない Hash の `find`（`ArrHashSliceConsFindBreak` など）に当てはめる
