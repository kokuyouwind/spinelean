# 段階158: Hash を約束の形に入れる（回しているあいだだけ書き換えて戻す番地）

docs/decisions/2026-12-08-hash-tmp-write.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`ChunkStopsWT`**・**`ChunkStopsET`** | `ChunkStopsW`・`ChunkStopsE` に、回しているあいだだけ書き換えて終わったら戻す番地 `T` を足した約束（`TmpWriteProtocol.lean`） |
| **`chunkStopsWT_of_ET`**・**`chunkStopsWT_of_W`**・**`chunkStopsET_of_E`**・**`chunkStopsE_of_ET`**・**`chunkStopsET_rebase`**・**`heapUpd_restore`** | 述語どうしの関係（`T` が空なら元の形と同じ）と、集め終えたときにヒープが元の形に戻ること |
| **`enumr_reverse_each_stopsGHT`** | Enumerator の `reverse_each` の一般形で、中の約束を `ChunkStopsWT` で受ける形（`EnumrRevNextLemmas.lean`。`enumr_reverse_each_stopsGH` はその系） |
| **`wi_chunkStopsET`** | `with_index` の Enumerator の `%each_pack` の `T` つきの形（`WiSelfLemmas.lean`。`wi_chunkStopsE` はその系） |
| **`wi_reverse_each_stopsELRT`** | `with_index(o).reverse_each` の `T` つきの形（`WiRevEachLemmas.lean`。`wi_reverse_each_stopsELR` はその系） |
| **`assocR`**・**`hash_each_enumr`**・**`hash_enum_chunkStopsET`** | ブロックなしの `h.each` の Enumerator と、その `%each_pack` が組の配列 `[k, v]` を順に渡すこと（`HashEnumRevLemmas.lean`） |
| **`hash_each_reverse_each_stopsE`**・**`hash_wi_reverse_each_stopsE`** | `h.each.reverse_each { ... }`・`h.each.with_index(o).reverse_each { ... }` は組を後ろから渡す |
| **`Specs.HashEachRev.hash_last_over_call`** | `h.each.reverse_each { \|k, v\| if v > m; r = k; break; end }` は値が `m` を超える最後の組のキーを返す（tests/programs/hash_each_rev.rb） |
| **`Specs.HashWiRev.hash_wi_last_over_call`** | `h.each.with_index(1).reverse_each { \|kv, i\| if kv[1] > m; r = i; break; end }` は値が `m` を超える最後の組の位置を返す（tests/programs/hash_wi_rev.rb） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`enumr_reverse_each_stopsGH`・`wi_chunkStopsE`・`wi_reverse_each_stopsELR` は、主張を
変えずに `T` つきの一般形の系として証明し直した。`HeapUpd.set_ge` は主張を変えずに `UniqPlainLemmas.lean` から `TmpWriteProtocol.lean` へ移した。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_each_rev.rb`（CRuby・Spinel・意味論の出力が一致する）と
`tests/programs/hash_wi_rev.rb`（CRuby と意味論が一致する。Spinel はコンパイル時に断る）を足した。

## 信頼する基盤

変えていない。
