# ブロックなしの `each_with_index` の Enumerator を `select` で回し、ブロックが例外で抜ける形（2026-12-08）

## 背景

`arr_ewi_pack_stopsE`・`range_ewi_pack_stopsE`（`EwiPackStopsLemmas.lean`、docs/decisions/2026-12-08-ewi-map-raise.md）を
`map`・`filter_map` の仕様に渡した例はあった（docs/decisions/2026-12-08-ewi-filter-map-raise.md）。`select` は、ブロックに渡った
組の配列（`%each_pack` が回ごとに作る新しい番地）をそのまま結果に集めるので、結果の中身を値の列としては言えず、ヒープの関係で言う必要があった。

## 決めたこと

新しい補題は足さず、同じ2つの補題を `enumr_select_stopsE`（`SelectExcLemmas.lean`）に渡して、仕様の例を書いた。
`tests/programs/ewi_select_raise.rb` と `Specs/EwiSelectRaise.lean`。

- `ewi_big_pairs_call`: `r = xs.each_with_index.select { |x, i| raise IndexError if i >= m; x > i }` を `rescue IndexError` で囲み、
  `r` を返す。要素の数 `L` が `m.toNat` 以下なら、結果は新しい配列で、その中身は組の配列の番地の列 `ps`、
  `ps` の番地の中身は順に `[xs[j], j]`（`xs[j] > j` の添字 `j` の順。`PairsAt st'.heap ps (bigPairs xs L)`）。そうでなければ nil
- `range_ewi_even_pairs_call`: `(lo..hi).each_with_index.select { |x, i| raise IndexError if i >= m; x % 2 == 0 }` の版

結果の中身の言い方は、Hash の `group_by` などで使っている `PairsAt`（`UniqEnumLemmas.lean`、番地の列と組の列が順に対応する）を使った。
`select` の不変条件 `J` には「集めた番地はどれも `%each_pack` の組を作り始めた番地より後ろ」を入れ、`select` が結果の配列
（その手前の番地）を書き換えても組の中身が変わらないことを言った。

意味論は変えていない。

## Spinel との差

`tests/programs/ewi_select_raise.rb` は CRuby・Spinel・意味論で出力が一致する。

## 次の候補

- 一番内側を `reverse_each` や `each_slice` の Enumerator にした `with_index(o).reverse_each`（`wi_reverse_each_stopsE` に
  その `ChunkStopsE` を渡す）
- `each_with_index.reject` の版（`enumr_reject_stopsE`、同じ `PairsAt` の不変条件で書ける）
