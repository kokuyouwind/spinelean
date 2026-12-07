# ブロックなしの `each_with_index` の Enumerator の `each` を例外で抜ける形（2026-12-08）

## 背景

ブロックなしの `xs.each_with_index`・`(lo..hi).each_with_index` が作る Enumerator は、`next` で回す仕様
（`Specs.EachWithIndexEnum.idx_sum_call`・`Specs.RangeEwiNext.range_isum_call`）はあったが、`each { |x, i| ... }` で回す
一般の仕様がなかった。`with_index(o)` の Enumerator の `each`（`enumr_wi_each_stopsE`、docs/decisions/2026-12-07-wi-each-stops.md）
とは通り道が違う。`Enumerator#each` は覚えたメソッドの名前で分け（`enumrCallE false`）、`each_with_index` なら、受けた2つの値を
そのまま `yield` するブロックをつけて受け手の組み込みの `each_with_index`（`eachIdxO`）を呼ぶ。`%each_pack`（`arr_ewi_packSeqR`）と
違って組の配列は作らない。

## 決めたこと

`EwiEachStopsLemmas.lean` を足した。

- `ewi_each_stopsE`: 受け手 `rv` の `each_with_index` が `i` 回目に値の列 `ys` の `i` 番目を読むなら、`each { |x, i| ... }` は
  `ys[i]` と添字 `i` を利用者のブロックに渡す。ブロックは成功して進むか、`break` か例外で抜けてよい（`ChunkStopsE` と同じ形の
  結論で、`arr_wi_each_stopsE` と同じ並びの前提）。受け手の違いは、`sendBlock` を `blockSendO` にする等式・`blockSendO` を
  `eachIdxO` にする等式・`i` 回目に読む値の3つの前提にまとめた
- `arr_ewi_each_stopsE`・`range_ewi_each_stopsE`: 配列（ブロックが配列の番地を書き換えない）と Range の当てはめ

仕様の例として `tests/programs/ewi_each_stops.rb` と `Specs/EwiEachStops.lean` を足した（`ewi_upto_call`・`range_ewi_upto_call`。
添字が `m` に達したら `raise IndexError` で抜け、`rescue IndexError` に来る）。意味論は変えていない。

## Spinel との差

`tests/programs/ewi_each_stops.rb` は CRuby・Spinel・意味論で一致する。

## 次の候補

- `with_index(o)` の Enumerator を `reverse_each` で包む向き（`xs.each.with_index(1).reverse_each`）の仕様。`reverse_each` の
  補題（`enumr_reverse_each_stopsGEM`）は中の値が決まった列（`seqR ys`）のときだけで、`with_index` は値を渡すたびに新しい組の配列を
  作るので、組の配列をヒープの関係で言う形に広げる必要がある
- ブロックなしの `each_with_index` の Enumerator を `reverse_each`・`each_slice` で包む形
