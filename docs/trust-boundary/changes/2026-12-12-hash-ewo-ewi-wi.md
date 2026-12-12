# Hash の each_with_object・each_with_index の Enumerator に with_index・each_with_object を重ねる

docs/decisions/2026-12-12-hash-ewo-ewi-wi.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `hashEwoR_mono`・`hashEwiR_mono` | Hash の `each_with_object`・`each_with_index` の Enumerator が渡す組の関係はヒープの末尾に足しても保たれる（HashEwoEwiWiLemmas.lean） |
| **`hash_ewo_wi_chunkStopsETX`** | Hash の `each_with_object(g).with_index(off)` の Enumerator の `%each_pack` は `i` 番目に組 `[[組, g], off + i]` を渡す |
| **`hash_ewi_ewo_chunkStopsETX`** | Hash の `each_with_index.each_with_object(g)` の Enumerator の `%each_pack` は `i` 番目に組 `[[組, i], g]` を渡す |
| **`hash_wi_ewo_chunkStopsETX`** | Hash の `each.with_index(off).each_with_object(g)` の Enumerator の `%each_pack` は `i` 番目に組 `[[組, off + i], g]` を渡す |
| **`Specs.HashEwoEwiWi.hash_ewo_wi_collect_call`** | Hash の `each_with_object(m).with_index(1).any?` で memo に組の値を足していく。足した数を返し、Hash は元のまま |
| **`Specs.HashEwoEwiWi.hash_ewi_ewo_count_call`** | Hash の `each_with_index.each_with_object(m).count` で、ブロックが memo に足してから `w[0]` を読む |
| **`Specs.HashEwoEwiWi.hash_wi_ewo_index_call`** | Hash の `each.with_index(o).each_with_object(m).find_index` で memo に番号を足していく |
| **`Specs.HashEwoEwiWi.hash_ewo_ewi_find_call`** | Hash の `each_with_object(m).each_with_index.find` が返す組 `[[組, memo], i]`（`HashKvMemoIdxAt`） |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。

## 意味論の範囲

変えていない。テストプログラム tests/programs/hash_ewo_ewi_wi.rb を足した（CRuby・Spinel・意味論で一致する）。

## 信頼する基盤

変わらない。
