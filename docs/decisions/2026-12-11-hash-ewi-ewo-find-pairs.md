# Hash の each_with_index・each_with_object の find が返す組を readPair で読む（2026-12-11）

## 背景

docs/decisions/2026-12-11-hash-find-pairs.md で、書き換えのない Hash の `find`（`each_cons`・`each_slice`・`Hash#find`）が返す組を
`readPair`・`readPairs` で言う系を足した。次の候補に「Hash の `each_with_index`・`each_with_object` の書き換えのない `find` が返す組を
`readPair` で言う系」を残していた。

調べると、`each_with_object(memo)` の Enumerator の約束（`hash_ewo_pack_stopsETX`）はあったが、ブロックなしの `h.each_with_index` の
Enumerator の約束はまだなく、`h.each_with_index.find` などは仕様を書けなかった（`h.each.with_index(o)` は `wi_chunkStopsETXSG` と
`hash_enum_chunkStopsETX` を重ねれば書ける）。書き換えのない `find` の仕様の例もなかったので、`readPair` の系ではなく、新しい Ruby の
ファイルの仕様として、はじめから `readPair` で言う。

## 決めたこと

意味論は変えない。

- 新しい補題のファイル `HashEwiPackLemmas.lean`
  - `hash_each_with_index_enumr`: ブロックなしの `h.each_with_index` は Hash と `each_with_index` を覚えた Enumerator を作る
  - `hash_ewi_pack_stopsETXI`（系 `hash_ewi_pack_stopsETX`）: その `%each_pack` は `i` 回目に新しい配列 `[組の配列, i]` を渡す
    （`hashEwiR`）。`HashEwoLemmas.lean` の `hash_ewo_pack_stopsETXI` と同じ形で、Hash の `each_with_index`（Enumerable の本体）が
    数える番号 `%i` の分だけ不変条件の環境が変わる。番号が整数のモードに収まることを前提にする
  - `hash_wi_chunkStopsETX`: `h.each.with_index(o)` の Enumerator の `%each_pack`（`wi_chunkStopsETXSG` に `hash_enum_chunkStopsETX` を
    重ねて `ChunkStopsETX` に戻す）
- tests/programs/hash_ewi_ewo_find_pairs.rb と `Specs/HashEwiEwoFindPairs.lean`。`ewo_find`・`ewi_find`・`wi_find` の仕様は、戻り値
  `[[k, v], x]` を `readFound`（`readPair` を2段）で読み戻すと `((k, v), x)` で、組と `x`（memo か番号）は `ps.find?`・
  `ps.zipIdx.find?` で決まる。見つからなければ nil（`FoundAs`）。Hash と出力は変えない

回す間に Hash を書き換えないので、読み戻した組は呼び出しの前の Hash の組そのもので、場合分けのない1つの式で言える。

## 次の候補

- `hash_ewi_pack_stopsETXI` を `count`・`any?`・`find_index` など、ほかの Enumerator のメソッドに当てはめる
- ブロックが Hash を書き換える `h.each_with_index` の Enumerator（`ChunkStopsETXS` 版）
