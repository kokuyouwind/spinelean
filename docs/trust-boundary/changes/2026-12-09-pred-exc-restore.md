# any?・all?・none? と Hash の each_slice・each_cons も、例外で抜けたあとに書き換えた番地が戻る

docs/decisions/2026-12-09-pred-exc-restore.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`chunkStopsETX_fwd`**・**`chunkStopsETX_layer`** | 受け渡しの段の `ChunkStopsETX` 版（`TmpWriteProtocol.lean`）。`chunkStopsETB_fwd`・`chunkStopsETB_layer` はその系 |
| **`enumr_pred_twoTX`** | 値を2つ渡す Enumerator の `any?`・`all?`・`none?` は、`%each_pack` が `ChunkStopsETX B X` なら、`X` のもとで例外で止まったときのヒープも `h` から `W0` だけの書き換え（`EnumrTwoPredLemmas.lean`）。`enumr_pred_twoTB` はその系 |
| **`hash_each_slice_stopsETX`**・**`hash_each_cons_stopsETX`** | Hash の `each_slice(n) { ... }`・`each_cons(n) { ... }` は `ChunkStopsETX B X`（`HashSliceConsWiRevLemmas.lean`）。`*_stopsETB` はその系 |
| **`hash_slice_enumr_chunkStopsETX`**・**`hash_cons_enumr_chunkStopsETX`** | その Enumerator の `%each_pack` の同じ形。`*_chunkStopsETB` はその系 |
| **`Specs.HashEwoPredRaise.any_raise_add_call`** | Hash の `each_with_object` の Enumerator の `any?` のブロックを `raise` で抜け、`rescue` したあとの `h[k] = 0` は RuntimeError にならない（`tests/programs/hash_ewo_pred_raise.rb`） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`chunkStopsETB_fwd`・`chunkStopsETB_layer`・`enumr_pred_twoTB`・
`hash_each_slice_stopsETB`・`hash_each_cons_stopsETB`・`hash_slice_enumr_chunkStopsETB`・`hash_cons_enumr_chunkStopsETB` は、主張を
そのままに新しい `X` つきの補題の系として証明し直した（一般化。既存の主張は系として従う）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_ewo_pred_raise.rb`（CRuby・Spinel・意味論が一致する）を足した。
