# 段階135: `n.times` の Enumerator の例外で抜けてよい形と、ブロックつき `with_index` の `break` だけの形

docs/decisions/2026-12-07-times-stops.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`seq_enum_pack_E`** | 覚えたメソッドの呼び出しが値の列を順に渡す組み込みの繰り返しなら、`%each_pack` は `ChunkStopsE` の形（ブロックが成功して進むか、`break` か例外で抜けてよい）。`seq_enum_pack_W` の例外の場合を足した形（`TimesStopsLemmas.lean`） |
| **`times_chunkStopsE`** | `n.times` の Enumerator の `%each_pack` は `ChunkStopsE` の形で `0, 1, …, n - 1` を渡す |
| **`enumr_with_index_stopsW`** | ブロックつきの `with_index(o) { ... }` の `ChunkStopsW` 版（元の `%each_pack` が `break` だけで抜ける形のとき。`n.times` を `reverse_each` で包んだものなど） |
| **`times_with_index_stopsE`**・**`times_wi_each_stopsE`** | `n.times.with_index(o) { ... }` と `n.times.with_index(o).each { ... }` の、ブロックが例外で抜けてもよい形 |
| **`Specs.TimesStops.twsum_call`** | `n.times.with_index(1) { \|x, i\| raise IndexError if i > m; t += x * i }` を `rescue IndexError` で囲んだメソッドは、最初の `min n.toNat m.toNat` 個の `x * (1 + x)` の和を返す（`tests/programs/times_stops.rb`） |
| **`Specs.TimesStops.rev_wsum_call`** | `n.times.reverse_each.with_index(1) { \|x, i\| break if i > m; t += x * i }` は、`n - 1, n - 2, …` のうち最初の `min n.toNat m.toNat` 個に添字（1 から）を掛けた和を返す |
| `tsumTo`・`rsumTo`・`revIter_one_times` | 上の仕様の部品 |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/times_stops.rb` と `tests/programs/spinel_bug_rev_with_index_break.rb` を足した
（CRuby と意味論の出力が一致する。Spinel は `reverse_each` の Enumerator の `with_index` のブロックに `break` があり回り終わると
NotImplementedError で止まる。`# spinel-bug:` 注釈つき、束 T33）。
