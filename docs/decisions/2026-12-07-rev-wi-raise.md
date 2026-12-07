# `reverse_each` の重ねのブロックつき `with_index(o)` を例外で抜ける形（2026-12-07）

## 背景

`reverse_each` で包んだ Enumerator のブロックつき `with_index(o) { ... }` は、`break` だけで抜ける形
（`enumr_with_index_stopsW` に `revChain_chunkStopsL` を重ねる。`Specs/TimesStops.lean` の `rev_wsum_call`）しか書けなかった。
この形は、`break` せずに回り終わると Spinel が NotImplementedError で止まる（束 T33）。`each_with_index` には例外で抜けてよい形
（`revChainS_each_with_index_stopsE`。docs/decisions/2026-12-07-rev-ewi-raise.md）があったが、`with_index(o)` にはなかった。

## 決めたこと

`ChunkStopsE`（成功して進むか、`break` か例外で抜けてよい）を `reverse_each` の重ねの `with_index(o)` に広げた。新しいファイル
`RevWiStopsLemmas.lean` に2つの補題を置いた。組み立ては `each_with_index` の版と同じで、最後に使う補題を
`enumr_with_index_stopsE` に替えただけである。

- `revSrc_with_index_stopsE`: 包まない一番内側（`n.times`・Range・配列の `each`）の Enumerator の `with_index(o) { ... }`
- `revChainS_with_index_stopsE`: 一番内側を `reverse_each` で `m` 段包んだ Enumerator の `with_index(o) { ... }` は、
  `revIter m ys` の `i` 番目と添字 `o + i` をブロックに渡す

`break` の代わりに例外で抜ける仕様の例を書くと、Spinel の T33 に当たらずに CRuby・Spinel・意味論で一致するテストになる。
意味論は変えていない。

## 仕様（`tests/programs/rev_wi_raise.rb`・`Specs/RevWiRaise.lean`）

- `rev_wraise(n, m)`: `n.times.reverse_each.with_index(1) { |x, i| raise IndexError if i > m; t += x * i }` を
  `rescue IndexError` で囲む。返す値は `rsumTo n.toNat (min n.toNat m.toNat)`（`rev_wsum` と同じ値）
- `range_rev_wraise(lo, hi, m)`: 一番内側を `(lo..hi).each` にした同じ形。返す値は
  `Σ_{j < min L m.toNat} (lo + (L - 1 - j)) * (1 + j)`（`rrsumTo`。`L` は Range の長さ）

## Spinel との差

`tests/programs/rev_wi_raise.rb` は CRuby・Spinel・意味論で一致する。

## 次の候補

- Range の `each_with_index` の Enumerator（ブロックなしの `(lo..hi).each_with_index`）を使う仕様の例
- `with_index(o)` の Enumerator の `each`（`enumr_wi_each_stopsE`）を `reverse_each` の重ねに当てはめる形
