# each_with_object の Enumerator に uniq・select を当てはめ、値を1つ渡す Enumerator の uniq の一般の仕様を足す（2026-12-08）

## 背景

docs/decisions/2026-12-08-ewo-pack-stops.md で、配列・Range の `each_with_object(memo)` の Enumerator の `%each_pack` を
`ChunkStopsE` の形で示し（`arr_ewo_pack_stopsE`・`range_ewo_pack_stopsE`）、`count`・`any?`・`map` に当てはめた。
残っていたのは `uniq`（`enumr_uniq_two`）と `select`（`enumr_select_stopsE`）への当てはめ、Hash を受け手にした場合、
値を1つ渡す Enumerator（`each` など）の `uniq` の一般の仕様。

## 決めたこと

- 当てはめの例 `tests/programs/ewo_uniq_select.rb`（CRuby・Spinel・意味論で一致）
  - `uniq`: `xs.each_with_object(k).uniq { |x, m| x > m }.size` は `uniqByL (· > k) xs` の長さ。Range の版も
  - `select`: `xs.each_with_object(k).select { |x, m| x > m }` は、ブロックに渡った組の配列 `[x, k]` そのものを集める。
    中身は順に `gtPairs xs k`（`k` より大きい要素と `k` の組）。Range の版も
- `enumr_uniq_one`（`EnumrOneUniqLemmas.lean`）: 受けた値をそのまま渡すメソッドを覚えた Enumerator（`ValsOther`）の
  `uniq { ... }` の一般の仕様。`enumr_uniq_two` の、値を分けない形。ブロックの1回は `uniq_one_step`
  （`uniq_blk_step` に、ブロックの前後のヒープの書き換えの範囲を足した形。`enumr_uniq_two` の `uniq_two_step` と同じ結論）。
  例は `(lo..up).each.uniq { |x| x > k }.size`
- 意味論は変えていない

## Hash を受け手にした場合を見送った理由

意味論は Hash の `each_with_object(memo)`（ブロックなし）も Enumerator にし、CRuby・Spinel と一致する（`count`・`any?`・`select`・
`uniq` で確かめた）。ただし Hash の繰り返しは回しているあいだだけ Hash の番地（動いている `each` の数）を書き換えるので、
`%each_pack` の約束は `ChunkStopsET`（`hash_enum_chunkStopsET`）になる。`enumr_count_two`・`enumr_uniq_two`・`enumr_select_stopsE` は
`ChunkStopsE` を受けるので、そのままでは当てはめられない。受け手の側に `ChunkStopsET` を受ける版（または、不変条件が Hash の番地の
書き換えで崩れないときに `ChunkStopsET` から `ChunkStopsE` を出す補題）が要るので、次の作業に回す。

## テスト

- `tests/programs/ewo_uniq_select.rb`（定理の対象）
