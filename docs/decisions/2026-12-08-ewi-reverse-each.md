# ブロックなしの `each_with_index` の Enumerator を `reverse_each` で包んで回す形（2026-12-08）

## 背景

`xs.each.with_index(1).reverse_each { ... }` の仕様は、Enumerator の `reverse_each` の一般形を、渡す値をヒープの関係で言う形
`enumr_reverse_each_stopsGH` に広げて書けるようになった（docs/decisions/2026-12-08-wi-reverse-each.md）。その次の候補の1つが、
ブロックなしの `each_with_index` が作る Enumerator を `reverse_each` で包む形（`xs.each_with_index.reverse_each { |x, i| ... }`）だった。

`each_with_index` の Enumerator の `%each_pack` には、ヒープを書き換えず `break` でだけ抜ける形（`arr_ewi_packSeqR`、`PackSeqR`）しか
なかった。`reverse_each` は集めた値を配列 `%r` に足していくので、中の `%each_pack` に渡すブロックはヒープの番地 `%r` を書き換える。
そのため `PackSeqR` は使えず、書き換えてよい番地を許した形が要る。

## 決めたこと

新しい `EwiRevEachLemmas.lean`:

- `ewi_pack_stopsE`: `each_with_index` の Enumerator の `%each_pack` を `ChunkStopsE`（書き換えてよい番地 `W` と例外を許した形）で
  言い直した一般形。受け手のブロックつきの `each_with_index` が `i` 回目に値の列 `ys` の `i` 番目を読む（`ewi_each_stopsE` と同じ前提
  `hsb`・`hidx`・`hnx`）なら、`i` 番目に新しい組の配列 `[ys[i], i]` を渡す（`ewiR ys lo`。`lo` は呼ぶときのヒープの長さの下限）
- `ewiR_stab`: 番地 `lo` より前しか書き換えないなら `ewiR` は崩れない
- `ewi_reverse_each_stopsE`: 上を `enumr_reverse_each_stopsGH` に渡し、`i` 回目に組 `[ys[n - 1 - i], n - 1 - i]` を渡す形
  （`revR n (ewiR ys (L + 1))`）。受け手が配列・Range の場合が `arr_ewi_reverse_each_stopsE`・`range_ewi_reverse_each_stopsE`

`with_index(o)` の場合（`arr_wi_reverse_each_stopsE`）と違って、`ewi_pack_stopsE` は値の関係の下限 `lo` を前提 `lo ≤ ヒープの長さ`
で受けるので、起点のヒープの取り直し（`chunkStopsE_rebase`）は要らない。

仕様の例として `tests/programs/ewi_rev_each.rb` と `Specs/EwiRevEach.lean` を足した（`ewi_last_over_call`。後ろから探して、`m` を
超える要素を見つけたら位置を `r` に入れて `break` で抜ける。答えは `m` を超える最後の要素の位置、なければ -1）。意味論は変えていない。

## Spinel との差

なし。固定した版の Spinel でも `xs.each_with_index.reverse_each { ... }` はコンパイルでき、CRuby・意味論と出力が一致する。

## 次の候補

- 一番内側を Range や `n.times` にした `with_index(o).reverse_each`（`range_wi_chunkStopsE` に当たる補題を足せば
  `arr_wi_reverse_each_stopsE` と同じ組み立て）
- `ewi_pack_stopsE` を使って、ブロックなしの `each_with_index` の Enumerator を `map`・`select` など `%each_pack` を回すメソッドで
  包む形を、ブロックが例外で抜けてよい形に広げる
