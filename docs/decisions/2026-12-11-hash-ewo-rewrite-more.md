# any?・find_index・count のブロックが受け手の Hash の既にあるキーの値を書き換える形（2026-12-11）

## 背景

docs/decisions/2026-12-11-hash-ewo-pred-rewrite.md は、Hash の `each_with_object(memo)`（ブロックなし）の Enumerator の `all?`・
`none?` のブロックが、回している最中に受け手の Hash の既にあるキーの値を書き換える形を、約束 `ChunkStopsETXS` と
`enumr_pred_twoTXBS`・`hash_ewo_pack_stopsETXS` で示した。次の候補に、同じ `%each_pack` を `any?`・`find`・`count`・`find_index` に
当てはめることを残していた。`any?` は `enumr_pred_twoTXBS` の `b0 = false` でそのまま書けるが、`find_index`・`count` の一般の仕様は
`ChunkStopsETX` の形しかなかった。

## 決めたこと

意味論は変えていない。2つの一般の仕様を `ChunkStopsETXS` に広げ、仕様の例 `tests/programs/hash_ewo_rewrite_more.rb` を足した。

- `enumr_find_index_twoTXBS`（EnumrTwoFindIndexBreakLemmas）・`enumr_count_twoTXS`（EnumrTwoCountLemmas）: `enumr_find_index_twoTXB`・
  `enumr_count_twoTX` に `SR`・`TR` を通した形。証明は `enumr_pred_twoTXBS` と同じ置き換えで、元の2つは同じ主張の系として残した
- `any_rewrite(h, t)`: `h.each_with_object(t).any? { |kv, m| h[m] = 0 if kv[1] < 0; kv[1] > m }`。値は読む値が `t` より大きい組が
  あれば true（`rwAnyVal`）
- `find_index_rewrite(h, t)`: 同じブロックの `find_index`。値は読む値が `t` より大きい最初の組の位置、なければ nil（`rwFiVal`）
- `count_rewrite(h, t)`: 同じブロックの `count`。全部の組を読み、読む値が `t` より大きい組の数（`rwCnt`）

読む値 `rdV`・止まる位置 `rwFirst`・書き換えた Hash `rwPairs` は `Specs.HashEwoPredRewrite` のものをそのまま使う。前提はどれも、キー `t`
があること、組の数が繰り返しの上限より小さいこと（`find_index`・`count` は位置・数が整数のモードに収まることも）。Hash は、読み終えた
ところまでに負の値を読んでいればキー `t` の値が 0 になり、動いている `each` の数は 0 に戻る。

`find` は値を2つ渡す Enumerator の一般の仕様がまだないので見送った。

## Spinel との差

Spinel は `all?`・`none?` と同じく `any?`・`find_index`・`count` でも回す前の値のまま判定する。下書き
reports/2026-12-11-hash-ewo-enumr-pred-stale-values.md（T10）に同じ根の例として足した。CRuby と意味論は一致する。

## 次の候補

- 値を2つ渡す Enumerator の `find`（`enumr_find_twoTXBS`）を足して、同じ形の `find` を示す
- Hash の `each_slice`・`each_cons` の Enumerator の述語で値を書き換える形
- `enumr_find_index_twoTXB` を Hash の `each_with_index` の Enumerator に当てはめる
