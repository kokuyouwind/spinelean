# all?・none? のブロックが受け手の Hash の既にあるキーの値を書き換える形

docs/decisions/2026-12-11-hash-ewo-pred-rewrite.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `ChunkStopsETXS`・`chunkStopsETXS_of_ETX` | `ChunkStopsETX` に、`J`・`Q` が崩れなくてよい書き換えを絞る関係 `TR` と、ブロックと呼び出しが保つ関係 `SR` を足した約束。`SR`・`TR` が自明なら `ChunkStopsETX` から従う（TmpWriteShapeProtocol） |
| **`enumr_pred_twoTXBS`** | `enumr_pred_twoTXB` を `ChunkStopsETXS` に広げた形。`enumr_pred_twoTXB` は同じ主張の系（EnumrTwoPredLemmas） |
| `blockLoop_assoc_dyn`・`each_assoc_dyn` | 組をその都度読む `%each_assoc`。読む組の列を前もって決めない形（HashEwoMutLemmas） |
| **`hash_ewo_pack_stopsETXS`** | Hash の `each_with_object(g)` の Enumerator の `%each_pack`。ブロックは Hash の番地を書き換えてよく、Hash の形（`HashShape`）を保つ。値は渡すときの Hash の `i` 番目の組（`hashEwoRM`）（HashEwoMutLemmas） |
| `hashShape_restore`・`hashCntOnly_iterSet`・`hashCntOnly_append` | 上の証明に使う、Hash の数の書き換えと戻しの補題 |
| **`Specs.HashEwoPredRewrite.all_rewrite_call`** | `h.each_with_object(t).all? { \|kv, m\| h[m] = 0 if kv[1] < 0; kv[1] <= m }` の値は `rwVal`、Hash は読み終えたところまでに負の値を読んでいればキー `t` の値が 0（`rwPairs`）で、動いている `each` の数は 0 に戻る。前提はキー `t` があること |
| **`Specs.HashEwoPredRewrite.none_rewrite_call`** | 同じ形の `none?`（ブロックの値は `kv[1] > m`） |

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない（`enumr_pred_twoTXB` は一般化した `enumr_pred_twoTXBS` の系として同じ主張で残した）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_ewo_pred_rewrite.rb` を足した。CRuby と意味論は一致し、Spinel は
回す前の値のまま判定する差（下書き reports/2026-12-11-hash-ewo-enumr-pred-stale-values.md）で出力が違う。

## 信頼する基盤

変更なし。
