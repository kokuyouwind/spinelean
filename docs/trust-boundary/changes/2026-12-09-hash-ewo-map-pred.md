# Hash の each_with_object の Enumerator を、値を2つ渡す Enumerator の map・any?・all?・none? に当てはめる

docs/decisions/2026-12-09-hash-ewo-map-pred.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_map_stopsE_twoT`** | 値を2つ渡す Enumerator の `map` の一般の仕様の、`%each_pack` が回しているあいだだけ番地 `T` を書き換えてよい形（`ChunkStopsET`。`MapExcLemmas.lean`）。`enumr_map_stopsE_two` はその系 |
| **`enumr_pred_twoT`** | 同じく `any?`・`all?`・`none?`（`EnumrTwoPredLemmas.lean`。書き換えて戻す番地は `TW`）。`enumr_pred_two` はその系 |
| **`Specs.HashEwoMapPred.hash_ewo_map_call`** | `h.each_with_object(k).map { \|kv, m\| kv[1] + m }` は組ごとの値と `k` の和の新しい配列（`tests/programs/hash_ewo_map_pred.rb`） |
| **`Specs.HashEwoMapPred.hash_ewo_any_call`** | `h.each_with_object(k).any? { \|kv, m\| kv[1] > m }` は値が `k` より大きい組があるかどうか |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`enumr_map_stopsE_two`・`enumr_pred_two` は主張をそのままに、新しい `T` つきの補題の
系として証明し直した（一般化。既存の主張は系として従う）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_ewo_map_pred.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変えていない。
