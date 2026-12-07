# 段階133: with_index の Enumerator の each の一般の仕様（途中で抜けてよい形）（2026-12-07）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、前の段の次の候補のうち
「with_index の Enumerator の `each`（`%with_index_each`）の一般の仕様」を選んだ。意味論は変えていない。凍結した主張も変えていない。

## これまでの仕様と足りなかったもの

`e.with_index(o).each { |x, i| ... }` は、意味論では `e` の `with_index(o) { |x, i| ... }` と同じ本体（`%with_index_each`）を回す。
これまでの一般の仕様は2つだけだった。

- `enumr_wi_each_untilW`: 遅くとも N 番目で `break` して抜ける形（終わりのない列のため）
- `enumr_wi_each_mapsW`: 最後まで回り、ブロックの値を集める形

ブロックが例外で抜ける場合と、ブロックの値を使わずに最後まで回るか途中で `break` する場合は書けなかった。

## 一般の形

元の Enumerator の `%each_pack` が `ChunkStopsE`（成功して進むか、`break` か例外で抜けてよい約束。配列・Range・
ArithmeticSequence・配列の `reverse_each`・ほかの `with_index` が満たす）で値 `R0 i` を渡すなら、`each { |x, i| ... }` も
同じ形の約束で、ブロックに `i` 番目の値と添字 `o + i` を渡す（`enumr_wi_each_stopsE`、`WiEachStopsLemmas.lean`）。

- 共通の本体の繰り返し `wi_core_stopsE` を、`wi_core_untilW`・`wi_core_maps` と同じ組み立てで書いた。利用者のブロックの1回ぶんは
  成功（既存の `wiBody_ok`）・`break`（`wiBody_brk`）・例外（`wiBody_exc`）の3つ
- `each` の外の段は、値を2つ受けてそのまま `yield` するブロック（`fwdBlk2_ok`・`fwdBlk2_brk` と、足した `fwdBlk2_exc`）
- 例外で抜けたときの状態は、`ChunkStopsE` と同じく「どの `env` でも `Q`」で受け、2段の `callBlockO` が `frames` を1つずつ外す
- Enumerator `a` の覚えた受け手・メソッド・引数（`WiRecv`）は呼んだときに1回だけ読むので、ブロックは `a` を書き換えてよい

`n.times` やそれを `reverse_each` で包んだ Enumerator（`times_packStopsW`・`revChain_chunkStopsL`）は例外の場合を述べない
`ChunkStopsW` の形なので、同じ組み立ての `ChunkStopsW` 版（`wi_core_stopsW`・`enumr_wi_each_stopsW`・`times_wi_each_stopsW`）も足した。

## 仕様（`tests/programs/wi_each_stops.rb`・`Specs/WiEachStops.lean`）

`(lo..hi).each.with_index(1).each { |x, i| raise IndexError if i > m; t += x * i }` を `rescue IndexError` で囲む。

- `wsum_upto_call`: 返す値は、要素の数を `L` として、最初の `min L m.toNat` 個の要素に添字（1 から）を掛けた和
  （Range を回し切る場合と、`m.toNat` 回目で例外で抜ける場合の両方）

CRuby・Spinel・意味論の出力は一致する。

## 対象にしなかったもの

- ブロックつきの `with_index(o) { ... }` の `ChunkStopsW` 版（`each` の版と同じ組み立てで書ける）
- `n.times` の Enumerator の `%each_pack` の `ChunkStopsE` 版（今は `ChunkStopsW` だけ）
