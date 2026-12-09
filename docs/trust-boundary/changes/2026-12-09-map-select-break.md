# 段階167: 値を2つ渡す Enumerator の `map`・`select`・`count`・`uniq` で、利用者のブロックの `break` を扱う

docs/decisions/2026-12-09-map-select-break.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_map_stopsE_twoTB`** | 値を2つ渡す Enumerator の `map` は、`%each_pack` が `ChunkStopsETB B` なら、利用者のブロックが `break` で抜けても同じ `break` で止まり、`B` のもとでヒープは `W0` と結果の配列だけの書き換え（`MapExcLemmas.lean`）。`enumr_map_stopsE_twoT` はその系 |
| **`enumr_select_stopsETB`** | `select`・`filter`・`find_all` の同じ形（`SelectExcLemmas.lean`）。`enumr_select_stopsET` はその系 |
| **`enumr_count_twoTB`** | `count` の同じ形（`EnumrTwoCountLemmas.lean`）。`enumr_count_twoT` はその系 |
| **`enumr_uniq_twoTB`** | `uniq` の同じ形（`EnumrTwoUniqLemmas.lean`）。`enumr_uniq_twoT` はその系 |
| `callBlockO_brkOut_ne` | `EndlessIndexLemmas.lean` から `YieldProtocol.lean` へ移した（主張は同じ） |
| **`Specs.HashEwoBreakRestore.map_then_add_call`**・**`count_then_add_call`** | Hash の `each_with_object` の Enumerator の `map`・`count` のブロックを `break` で抜けたあとの `h[k] = 0` は RuntimeError にならない（`tests/programs/hash_ewo_break_restore.rb`） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`enumr_map_stopsE_twoT`・`enumr_select_stopsET`・`enumr_count_twoT`・`enumr_uniq_twoT` は、
主張をそのままに新しい `B` つきの補題の系として証明し直した（一般化。既存の主張は系として従う）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_ewo_break_restore.rb`（CRuby・Spinel・意味論が一致する）を足した。
