# any?・find_index・count のブロックが受け手の Hash の既にあるキーの値を書き換える形

docs/decisions/2026-12-11-hash-ewo-rewrite-more.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_find_index_twoTXBS`** | `enumr_find_index_twoTXB` を `ChunkStopsETXS` に広げた形。`enumr_find_index_twoTXB` は同じ主張の系（EnumrTwoFindIndexBreakLemmas） |
| **`enumr_count_twoTXS`** | `enumr_count_twoTX` を `ChunkStopsETXS` に広げた形。`enumr_count_twoTX` は同じ主張の系（EnumrTwoCountLemmas） |
| **`Specs.HashEwoRewriteMore.any_rewrite_call`** | `h.each_with_object(t).any? { \|kv, m\| h[m] = 0 if kv[1] < 0; kv[1] > m }` の値は `rwAnyVal`、Hash は読み終えたところまでに負の値を読んでいればキー `t` の値が 0 で、動いている `each` の数は 0 に戻る。前提はキー `t` があること |
| **`Specs.HashEwoRewriteMore.find_index_rewrite_call`** | 同じブロックの `find_index`。値は `rwFiVal`（最初の位置か nil） |
| **`Specs.HashEwoRewriteMore.count_rewrite_call`** | 同じブロックの `count`。値は `rwCnt ps t ps.length` |

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない（`enumr_find_index_twoTXB`・`enumr_count_twoTX` は一般化した形の系として同じ主張で残した）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_ewo_rewrite_more.rb` を足した。CRuby と意味論は一致し、Spinel は
回す前の値のまま判定する差（下書き reports/2026-12-11-hash-ewo-enumr-pred-stale-values.md）で出力が違う。

## 信頼する基盤

変更なし。
