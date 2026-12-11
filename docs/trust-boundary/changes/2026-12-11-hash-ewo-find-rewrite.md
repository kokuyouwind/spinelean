# find のブロックが受け手の Hash の既にあるキーの値を書き換える形

docs/decisions/2026-12-11-hash-ewo-find-rewrite.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_find_TXBS`** | `enumr_find_TXB` を `ChunkStopsETXS` に広げた形。`enumr_find_TXB` は同じ主張の系（EnumrFindBreakLemmas） |
| **`Specs.HashEwoFindRewrite.find_rewrite_call`** | `h.each_with_object(t).find { \|kv, m\| h[m] = 0 if kv[1] < 0; kv[1] > m }` の値は `RwFindRes`（読む値が `t` より大きい最初の組のキーと読んだ値の配列と `t` の配列か、nil）。Hash は読み終えたところまでに負の値を読んでいればキー `t` の値が 0 で、動いている `each` の数は 0 に戻る。前提はキー `t` があること |

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない（`enumr_find_TXB` は一般化した形の系として同じ主張で残した）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_ewo_find_rewrite.rb` を足した。CRuby と意味論は一致し、Spinel は
回す前の値のまま判定する差（下書き reports/2026-12-11-hash-ewo-enumr-pred-stale-values.md）で出力が違う。

## 信頼する基盤

変更なし。
