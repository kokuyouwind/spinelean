# 段階166: Hash の `each` の Enumerator・`each_slice`・`each_cons` でも、`break` のあとに Hash の番地が戻る

docs/decisions/2026-12-09-hash-break-restore.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`chunkStopsETB_fwd`**・**`chunkStopsETB_layer`** | 受け渡しの段の `ChunkStopsETB` 版（`TmpWriteProtocol.lean`）。`chunkStopsET_fwd`・`chunkStopsET_layer` はその系 |
| **`hash_enum_chunkStopsETB`** | ブロックなしの `h.each` の Enumerator の `%each_pack` は、どの `B` についても `ChunkStopsETB`（`HashEnumRevLemmas.lean`）。`hash_enum_chunkStopsET` はその系。`hashIterSet_restore` を `HashEwoLemmas.lean` から移した |
| **`hash_each_slice_stopsETB`**・**`hash_each_cons_stopsETB`** | Hash の `each_slice(n) { ... }`・`each_cons(n) { ... }` は、どの `B` についても `ChunkStopsETB`（`HashSliceConsWiRevLemmas.lean`）。`*_stopsET` はその系 |
| **`hash_slice_enumr_chunkStopsETB`**・**`hash_cons_enumr_chunkStopsETB`** | その Enumerator の `%each_pack`。`*_chunkStopsET` はその系 |
| **`Specs.HashSliceBreakRestore.slice_count_then_add_call`**・**`cons_count_then_add_call`** | `each_slice`・`each_cons` のブロックを `break` で抜けたあとの `h[k] = 0` は RuntimeError にならず、数えた数を返し、Hash は `k` に 0 を足したもの（`tests/programs/hash_slice_break_restore.rb`） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`chunkStopsET_fwd`・`chunkStopsET_layer`・`hash_enum_chunkStopsET`・
`hash_each_slice_stopsET`・`hash_each_cons_stopsET`・`hash_slice_enumr_chunkStopsET`・`hash_cons_enumr_chunkStopsET` は、主張をそのままに
新しい `B` つきの補題の系として証明し直した（一般化。既存の主張は系として従う）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_break_restore.rb`（CRuby・Spinel・意味論が一致する）を足した。
