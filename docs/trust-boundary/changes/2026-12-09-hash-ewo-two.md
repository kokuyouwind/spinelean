# Hash の each_with_object の Enumerator を、値を2つ渡す Enumerator の count・uniq・select に当てはめる

docs/decisions/2026-12-09-hash-ewo-two.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_count_twoT`** | 値を2つ渡す Enumerator の `count { ... }` の一般の仕様の、`%each_pack` が回しているあいだだけ番地 `T` を書き換えてよい形（`ChunkStopsET`。`EnumrTwoCountLemmas.lean`）。`enumr_count_two` はその系 |
| **`enumr_uniq_twoT`** | 同じく `uniq { ... }`（`EnumrTwoUniqLemmas.lean`）。`enumr_uniq_two` はその系 |
| **`enumr_select_stopsET`** | 同じく `select`・`filter`・`find_all`（`SelectExcLemmas.lean`）。`enumr_select_stopsE` はその系 |
| **`HeapUpd.trans_ge`** | 2つ目の書き換えが起点のヒープより後ろの番地を書き換えてもよい `HeapUpd.trans`（`EnumrTwoUniqLemmas.lean`） |
| **`hash_each_with_object_enumr`** | ブロックなしの `h.each_with_object(g)` が作る Enumerator（`HashEwoLemmas.lean`） |
| **`hash_ewo_pack_stopsET`** | その Enumerator の `%each_pack` は `i` 回目に新しい配列 `[組の配列 [k, v], g]` を渡す（`hashEwoR`。`ChunkStopsET`、`T` は Hash の番地） |
| **`Specs.HashEwoTwo.hash_ewo_count_call`** | `h.each_with_object(k).count { \|kv, m\| kv[1] > m }` は値が `k` より大きい組の数（`tests/programs/hash_ewo_two.rb`） |
| **`Specs.HashEwoTwo.hash_ewo_uniq_call`** | `h.each_with_object(k).uniq { \|kv, m\| kv[0] > m }.size` はキーが `k` より大きいかどうかで分けた種類の数 |
| **`Specs.HashEwoTwo.hash_ewo_select_call`** | `h.each_with_object(k).select { \|kv, m\| kv[1] > m }` は組 `[[k, v], memo]` の配列の番地を集めた新しい配列で、中身は順に値が `k` より大きい組 |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`enumr_count_two`・`enumr_uniq_two`・`enumr_select_stopsE` は主張をそのままに、
新しい `T` つきの補題の系として証明し直した（一般化。既存の主張は系として従う）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_ewo_two.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変えていない。
