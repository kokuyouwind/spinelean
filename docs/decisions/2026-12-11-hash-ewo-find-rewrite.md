# find のブロックが受け手の Hash の既にあるキーの値を書き換える形（2026-12-11）

## 背景

docs/decisions/2026-12-11-hash-ewo-rewrite-more.md は、Hash の `each_with_object(memo)`（ブロックなし）の Enumerator の `any?`・
`find_index`・`count` のブロックが回している最中に受け手の Hash の既にあるキーの値を書き換える形を示した。`find` は
「値を2つ渡す Enumerator の `find` の一般の仕様がまだない」として見送り、次の候補に `enumr_find_twoTXBS` を足すことを残していた。

## 決めたこと

意味論は変えていない。一般の仕様を1つ `ChunkStopsETXS` に広げ、仕様の例 `tests/programs/hash_ewo_find_rewrite.rb` を足した。

- `enumr_find_TXBS`（EnumrFindBreakLemmas）: `enumr_find_TXB` に `SR`・`TR` を通した形。元の `enumr_find_TXB` は同じ主張の系として残した。
  証明は `enumr_find_index_twoTXBS` と同じ置き換え
- 値を2つ渡す版は別に作らなかった。意味論の `Enumerator#find`（`enumrFindBody`）は `enumrValsE` を通さず、`%each_pack` がまとめた
  `[組の配列, memo]` を分けずに1つの値としてブロックに渡す（ブロックの引数 `|kv, m|` は `yieldArgs` が配列を分ける）。返す値も
  その配列なので、値を1つ渡す版 `enumr_find_TXBS` がそのまま当てはまる。前の記録の `enumr_find_twoTXBS` という名前は使わない
- `find_rewrite(h, t)`: `h.each_with_object(t).find { |kv, m| h[m] = 0 if kv[1] < 0; kv[1] > m }`。値は、読む値が `t` より大きい
  最初の組 `i` があれば `[[i 番目のキー, rdV ps t i], t]` の配列、なければ nil（`RwFindRes`）。Hash は `find_index_rewrite` と同じ

読む値 `rdV`・止まる位置 `rwFirst`・書き換えた Hash `rwPairs` は `Specs.HashEwoPredRewrite`、`rwFirst_of_none`・`rwFirst_of_some` は
`Specs.HashEwoRewriteMore` のものを使う。

## Spinel との差

Spinel は `all?`・`any?` などと同じく `find` でも回す前の値のまま判定する（下書き reports/2026-12-11-hash-ewo-enumr-pred-stale-values.md、
T10 に例を足した）。CRuby と意味論は一致する。

調べる途中で、Hash の `each_cons(2)` の Enumerator の `count` のブロックが後の組の値を書き換える形でも同じ差が出た
（`h = { 1 => -1, 2 => 9, 3 => 5, 4 => 7 }; h.each_cons(2).count { |s| h[3] = 0 if s[0][1] < 0; s[1][1] > 4 }` は CRuby と意味論が 2、
Spinel が 3）。これも同じ下書きに足した。

## 次の候補

- Hash の `each_slice`・`each_cons` の Enumerator の述語で値を書き換える形。今の `hash_slice_enumr_chunkStopsETX`・
  `hash_cons_enumr_chunkStopsETX` は回す前の組の列で値を言うので、`hash_ewo_pack_stopsETXS` と同じく組をその都度読む形の
  `ChunkStopsETXS` 版が要る
- `enumr_find_index_twoTXB` を Hash の `each_with_index` の Enumerator に当てはめる
