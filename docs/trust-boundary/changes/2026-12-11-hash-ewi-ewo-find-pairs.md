# Hash の each_with_index・each_with_object の find が返す組を readPair で読む

docs/decisions/2026-12-11-hash-ewi-ewo-find-pairs.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`hash_each_with_index_enumr`** | ブロックなしの `h.each_with_index` が作る Enumerator（HashEwiPackLemmas.lean） |
| **`hash_ewi_pack_stopsETXI`**・`hash_ewi_pack_stopsETX` | その `%each_pack` は `i` 回目に新しい配列 `[組の配列, i]` を渡す（`break`・例外で抜けてよく、抜けたあとも Hash の番地が戻る） |
| **`hash_wi_chunkStopsETX`** | `h.each.with_index(o)` の Enumerator の `%each_pack`（`wi_chunkStopsETXSG` と `hash_enum_chunkStopsETX` を重ねる） |
| **`Specs.HashEwiEwoFindPairs.ewo_find_call`** | `h.each_with_object(t).find { \|kv, m\| kv[1] > m }` の戻り値を `readFound` で読むと、`ps.find?` で決まる組と `t`。なければ nil |
| **`Specs.HashEwiEwoFindPairs.ewi_find_call`** | `h.each_with_index.find { \|kv, i\| kv[1] > i }` の戻り値は、`ps.zipIdx.find?` で決まる組と番号 |
| **`Specs.HashEwiEwoFindPairs.wi_find_call`** | `h.each.with_index(o).find { \|kv, i\| kv[1] == i }` の戻り値は、`ps.zipIdx.find?` で決まる組と番号 `o + i` |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

変えていない。凍結した主張も既存の補題・仕様の主張もそのまま。

## 意味論の範囲

意味論は変えていない。テストプログラム tests/programs/hash_ewi_ewo_find_pairs.rb を足した（CRuby・Spinel・意味論で一致する）。
