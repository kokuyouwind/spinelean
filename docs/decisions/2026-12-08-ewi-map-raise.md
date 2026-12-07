# ブロックなしの `each_with_index` の Enumerator を `map` で回し、ブロックが例外で抜ける形（2026-12-08）

## 背景

`ewi_pack_stopsE`（`EwiRevEachLemmas.lean`、docs/decisions/2026-12-08-ewi-reverse-each.md）は、`each_with_index` の Enumerator の
`%each_pack` を、書き換えてよい番地と例外を許した形（`ChunkStopsE`）で言う。これまでは `reverse_each` の中でしか使っていなかった。
`map`・`select`・`reject`・`filter_map` の一般の仕様（`enumr_map_stopsE`・`enumr_select_stopsE` など、
docs/decisions/2026-12-06-map-exc.md・docs/decisions/2026-12-06-select-exc.md）は `%each_pack` の `ChunkStopsE` を前提に取るので、
受け手が配列・Range の場合に `ewi_pack_stopsE` を当てはめれば、`xs.each_with_index.map { |x, i| ... }` のブロックが例外で抜ける形が
言える。

## 決めたこと

`EwiPackStopsLemmas.lean` を足した。

- `arr_ewi_pack_stopsE`: 番地 `b` の配列 `ys` の `each_with_index` を覚えた Enumerator の `%each_pack` は、`i` 番目に新しい組の配列
  `[ys[i], i]` を渡す（`ewiR`）。ブロックは配列 `b` と Enumerator を書き換えない
- `range_ewi_pack_stopsE`: Range `lo..up` の場合。`i` 番目に組 `[lo + i, i]` を渡す

`map` などのメソッドごとの系は作らず、仕様の証明で `enumr_map_stopsE` などに直接渡す（`RangeSelectExc` が `range_enum_stopsE` を
渡すのと同じ）。2つの補題で `map`・`select`・`reject`・`filter_map` のどれにも渡せるため。

仕様の例として `tests/programs/ewi_map_raise.rb` と `Specs/EwiMapRaise.lean` を足した。

- `ewi_prefix_call`: `r = xs.each_with_index.map { |x, i| raise IndexError if i >= m; t += x * i }` を `rescue IndexError` で囲み、
  `r` を返す。要素の数 `L` が `m.toNat` 以下なら、要素に添字を掛けた途中の和の新しい配列 `[asumTo xs 1, ..., asumTo xs L]` を返し、
  そうでなければ nil を返す
- `range_ewi_prefix_call`: `(lo..hi).each_with_index.map { ... }` の版（途中の和は `rsumTo lo`）

意味論は変えていない。

## Spinel との差

`tests/programs/ewi_map_raise.rb` は CRuby・Spinel・意味論で出力が一致する。

## 次の候補

- 同じ補題を `enumr_select_stopsE`・`enumr_filter_map_stopsE` に渡して、`each_with_index.select { |x, i| ... }` などの仕様を書く
  （ブロックに渡る組の配列が結果に入るので、結果の配列の中身はヒープの関係として言う）
- 一番内側を `reverse_each` や `each_slice` の Enumerator にした `with_index(o).reverse_each`（`wi_reverse_each_stopsE` に
  その `ChunkStopsE` を渡す）
