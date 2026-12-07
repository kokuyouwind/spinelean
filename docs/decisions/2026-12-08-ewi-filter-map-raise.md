# ブロックなしの `each_with_index` の Enumerator を `filter_map` で回し、ブロックが例外で抜ける形（2026-12-08）

## 背景

`arr_ewi_pack_stopsE`・`range_ewi_pack_stopsE`（`EwiPackStopsLemmas.lean`、docs/decisions/2026-12-08-ewi-map-raise.md）は、
`each_with_index` の Enumerator の `%each_pack` を、例外を許した形（`ChunkStopsE`）で言う。これまでは `map` の仕様
（`enumr_map_stopsE`）に渡した例しかなかった。

## 決めたこと

新しい補題は足さず、同じ2つの補題を `enumr_filter_map_stopsE`（`SelectExcLemmas.lean`）に渡して、仕様の例を書いた。
`tests/programs/ewi_filter_map_raise.rb` と `Specs/EwiFilterMapRaise.lean`。

- `ewi_big_prod_call`: `r = xs.each_with_index.filter_map { |x, i| raise IndexError if i >= m; x * i if x > i }` を
  `rescue IndexError` で囲み、`r` を返す。要素の数 `L` が `m.toNat` 以下なら、添字より大きい要素について要素と添字の積を集めた
  新しい配列 `bigProd xs L` を返し、そうでなければ nil を返す
- `range_ewi_even_sum_call`: `(lo..hi).each_with_index.filter_map { |x, i| raise IndexError if i >= m; x + i if x % 2 == 0 }` の版
  （偶数の要素について要素と添字の和を集める）

`filter_map` は集めた値がブロックの値そのもの（整数）なので、結果の配列の中身を値の列としてそのまま言える。
`select` はブロックに渡る組の配列（新しい番地）が結果に入るので、中身をヒープの関係として言う必要があり、次に回した。

意味論は変えていない。

## Spinel との差

`tests/programs/ewi_filter_map_raise.rb` は CRuby・Spinel・意味論で出力が一致する。

## 次の候補

- `each_with_index.select { |x, i| ... }` の仕様（結果の配列の要素は組の配列の番地で、その中身が `[xs[i], i]` であることを言う）
- 一番内側を `reverse_each` や `each_slice` の Enumerator にした `with_index(o).reverse_each`（`wi_reverse_each_stopsE` に
  その `ChunkStopsE` を渡す）
