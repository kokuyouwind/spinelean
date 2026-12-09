# 例外で抜けたあとも、回しているあいだだけ書き換えた番地が戻る

docs/decisions/2026-12-09-tmp-write-exc-restore.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`ChunkStopsETX`**・`chunkStopsETB_of_X`・`chunkStopsETX_of_B` | `ChunkStopsETB B` に例外の `X` を足した約束。`X` が偽なら `ChunkStopsETB B` と行き来する（`TmpWriteProtocol.lean`） |
| **`hash_ewo_pack_stopsETX`** | Hash の `each_with_object` の Enumerator の `%each_pack` は `ChunkStopsETX B X`（`HashEwoLemmas.lean`）。`hash_ewo_pack_stopsETB` はその系 |
| **`hash_enum_chunkStopsETX`** | Hash の `each` の Enumerator の `%each_pack` の同じ形（`HashEnumRevLemmas.lean`）。`hash_enum_chunkStopsETB` はその系 |
| **`enumr_map_stopsE_twoTX`**・**`enumr_select_stopsETX`**・**`enumr_count_twoTX`**・**`enumr_uniq_twoTX`** | 値を2つ渡す Enumerator の `map`・`select`・`count`・`uniq` は、`%each_pack` が `ChunkStopsETX B X` なら、`X` のもとで例外で止まったときのヒープも `h` から `W0`（と結果の配列）だけの書き換え。`*TB`・`*ETB` 版はその系 |
| **`Specs.HashEwoRaiseRestore.map_raise_add_call`**・**`count_raise_add_call`** | Hash の `each_with_object` の Enumerator の `map`・`count` のブロックを `raise` で抜け、`rescue` したあとの `h[k] = 0` は RuntimeError にならない（`tests/programs/hash_ewo_raise_restore.rb`） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`hash_ewo_pack_stopsETB`・`hash_enum_chunkStopsETB`・`enumr_map_stopsE_twoTB`・
`enumr_select_stopsETB`・`enumr_count_twoTB`・`enumr_uniq_twoTB` は、主張をそのままに新しい `X` つきの補題の系として証明し直した
（一般化。既存の主張は系として従う）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_ewo_raise_restore.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変わらない。
