# 配列と Range の each_cons・each_slice に引数なしの with_index を重ねた Enumerator の find（2026-12-11）

## 背景

docs/decisions/2026-12-11-arr-range-slice-cons-wi0.md で、配列・Range の `each_cons(n)`・`each_slice(n)` に引数なしの `with_index` を
重ねた Enumerator の `any?`・`find_index`・`all?`・`count` を示した。同じ Enumerator の `find` は、見つけたときに組 `[窓・区切り, 番号]` の
配列を返すので、値の形を仕様に書く必要があり、残っていた。

## 決めたこと

意味論は変えていない。新しい補題のファイルも足していない。

- 値を2つ渡す Enumerator の `find` は、組の配列を1つの値として `%each_pack` から受け取り、ブロックの引数 `|w, i|` に分ける
  （docs/decisions/2026-12-11-hash-ewi-rewrite.md と同じ）。そこで値を1つ渡す `enumr_find_TXB` に、`arr_cons_wi_chunkStopsE` などの
  値の関係 `wiR` をそのまま入れる
- 返す組は仕様のファイルの述語 `WiPairAt H r i xs` で言う: `r` は番地 `p` の配列 `[窓・区切り, i]`、窓・区切りは番地 `q` の配列 `xs`。
  ブロックがヒープを書き換えないので、`HeapUpd` で保たれる（`WiPairAt.upd`）

仕様の例 `tests/programs/arr_range_slice_cons_wi0_find.rb`（`Specs.ArrRangeSliceConsWi0Find`）。どれもブロックは利用者の `break nil` で
抜けてよい:

- `arr_cons_wi_find(a, n, t)`: `a.each_cons(n).with_index.find { |w, i| break nil if w[0] > t; w[0] == i }`
- `arr_slice_wi_find(a, n, t)`: `a.each_slice(n).with_index.find { |s, i| break nil if i > t; s[0] == i }`
- `range_cons_wi_find(lo, hi, n, t, u)`: `(lo..hi).each_cons(n).with_index.find { |w, i| break nil if w[0] > t; i == u }`
- `range_slice_wi_find(lo, hi, n, t, u)`: `(lo..hi).each_slice(n).with_index.find { |s, i| break nil if s[0] > t; i >= u }`

## Spinel との差

なし。CRuby・Spinel・意味論の出力は一致した。

## 次の候補

- `readPairs`（docs/decisions/2026-12-11-pair-read.md）を書き換えのない Hash の `find`（`ArrHashSliceConsFindBreak` など）に当てはめる
- 配列・Range の `each_cons`・`each_slice` に `with_index(off)`（引数あり）や `each_with_index` を重ねた Enumerator の述語と `find`
