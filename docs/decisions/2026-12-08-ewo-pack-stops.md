# each_with_object の Enumerator の %each_pack を例外で抜けてよい形で示す（2026-12-08）

## 背景

docs/decisions/2026-12-08-enumerator-two-uniq.md で、値を2つ渡す Enumerator（`each_with_index`・`with_index`・`each_with_object`）の
`count`・`any?`・`all?`・`none?`・`uniq`・`map` などの一般の仕様（`enumr_count_two`・`enumr_pred_two`・`enumr_uniq_two`・
`enumr_map_stopsE_two`）を `with_index(off)` と Range の `each_with_index` に当てはめた。これらは `%each_pack` を
`ChunkStopsE`（ブロックが成功・`break`・例外で抜けてよい約束）の形で受けるが、`each_with_object` の Enumerator の `%each_pack` には
その形の補題がなく、当てはめられなかった。

意味論では、ブロックなしの `xs.each_with_object(memo)` は Enumerable の本体（`enumrWrapM`）が `each_with_object` と memo を覚えた
Enumerator を作る。`%each_pack` は受け手の `each_with_object(memo)` に、受けた2つの値を組の配列 `[x, memo]` にまとめて `yield`
するブロックを渡す。配列・Range の `each_with_object` は組み込み（`blockLoop (memoBlk blk memo)`、CRuby の `rb_yield_values(2, i, memo)`）。

## 決めたこと

- `ewo_pack_stopsE`（`EwoPackStopsLemmas.lean`）: `each_with_index` の版 `ewi_pack_stopsE` の写しで、受け手の `each_with_object(g)` が
  `i` 回目に値の列 `ys` の `i` 番目を読むなら、`%each_pack` は `i` 番目に新しい組の配列 `[ys[i], g]` を渡す（`ewoR`）。
  受け手は `hsb`・`hloop`・`hnx` の3つの前提で抽象化し、配列・Range の版（`arr_ewo_pack_stopsE`・`range_ewo_pack_stopsE`）を足した。
  memo が番地なら、その中身はブロックが書き換えてよい（`W` に入れてよい）
- 繰り返しの補題 `blockLoop_seq_stopsI` を足した（`blockLoop_seq_stops` の、読む値が不変条件に頼ってよい形。配列の `arrNext` は
  ヒープを読むので要る）。`ewiBlk_pre2` は `ewiBlk_pre` の2つ目の値を何でもよくした形
- Enumerator を作る補題 `arr_each_with_object_enumr`・`range_each_with_object_enumr`（`arr_each_with_index_enumr` の写し）
- 当てはめの例: 配列の `each_with_object(k)` の Enumerator の `count`・`any?`・例外で抜ける `map`、Range の `count`

## テスト

- `tests/programs/ewo_two_apply.rb`（定理の対象。CRuby・Spinel・意味論で一致）
