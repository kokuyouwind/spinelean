# Hash の each_slice・each_cons に each_with_object と with_index を両方重ねる

docs/decisions/2026-12-12-hash-slice-cons-ewo-wi.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `wi_chunkStopsETX`・`ewo_enumr_chunkStopsETX` | 中の Enumerator の約束が `ChunkStopsETX` のときの `with_index(off)`・`each_with_object(g)` の Enumerator の `%each_pack`（`wi_chunkStopsETXSG`・`ewo_enumr_chunkStopsETXSG` の系。HashSliceConsEwoWiLemmas.lean） |
| **`hash_slice_ewo_wi_chunkStopsETX`**・**`hash_cons_ewo_wi_chunkStopsETX`** | Hash の `each_slice(n)`・`each_cons(n)` に `each_with_object(g).with_index(off)` を重ねた Enumerator の `%each_pack` は `i` 番目に組 `[[区切り・窓, g], off + i]` を渡す |
| **`hash_slice_wi_ewo_chunkStopsETX`**・**`hash_cons_wi_ewo_chunkStopsETX`** | 順を逆にした `with_index(off).each_with_object(g)`。`i` 番目に組 `[[区切り・窓, off + i], g]` を渡す |
| **`Specs.HashSliceConsEwoWi.hash_slice_wi_collect_call`** | Hash の `each_slice(k).each_with_object(m).with_index(1).any?` で memo に区切りの最初の値を足していく。足した数を返し、Hash は元のまま |
| **`Specs.HashSliceConsEwoWi.hash_cons_ewi_count_up_call`** | Hash の `each_cons(2).each_with_object(m).each_with_index.count` で、ブロックが memo に足してから `w[i]` を読む |
| **`Specs.HashSliceConsEwoWi.hash_slice_wio_ewo_index_call`** | Hash の `each_slice(k).with_index(o).each_with_object(m).find_index` で memo に番号を足していく |
| **`Specs.HashSliceConsEwoWi.hash_cons_wi_ewo_find_call`** | Hash の `each_cons(2).with_index(1).each_with_object(m).find` が返す組 `[[窓, 1 + i], memo]`（`HashWiWinMemoAt`） |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。

## 意味論の範囲

変えていない。テストプログラム tests/programs/hash_slice_cons_ewo_wi.rb を足した（CRuby・Spinel・意味論で一致する）。

## 信頼する基盤

変わらない。
