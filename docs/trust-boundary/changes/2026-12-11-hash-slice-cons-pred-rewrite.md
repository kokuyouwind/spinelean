# Hash の each_slice・each_cons の述語のブロックが受け手の Hash の値を書き換える形

docs/decisions/2026-12-11-hash-slice-cons-pred-rewrite.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `ChunkStopsETXSG` と `chunkStopsETXSG_of_ETXS`・`_of_ETX`・`_mono_R_lt`・`_mono_G`・`_fwd`・`_layer` | `ChunkStopsETXS` に「呼ぶ側の不変条件が成り立つヒープで `G` が成り立つ」前提を足した約束と、その移し方（TmpWriteReadProtocol） |
| **`hash_cons_enumr_chunkStopsETXSG`**・**`hash_slice_enumr_chunkStopsETXSG`** | Hash の `each_cons(n)`・`each_slice(n)` の Enumerator の `%each_pack` は、読む組の列 `F` を `hashConsRead`・`hashSliceRead` で守らせれば `ChunkStopsETXSG` を満たす（HashSliceConsRewriteLemmas） |
| **`enumr_pred_TXBSG`**・**`enumr_find_TXBSG`**・**`enumr_count_TXSG`** | `any?`・`all?`・`none?`・`find`・`count` の受け側を `ChunkStopsETXSG` に広げた形。元の `enumr_pred_TXB`・`enumr_find_TXBS`・`enumr_count_TX` は同じ主張の系 |
| **`Specs.HashSliceConsPredRewrite.cycle_count_call`** | キーが `0…L-1`・値が `g j` の Hash で `cycle_count(h, K)`（`0 < K ≤ L`）は、値の列 `g (j % K)` の窓の最後の値が正の数を返し、Hash は値が `g (j % K)` になる |
| **`Specs.HashSliceConsPredRewrite.cycle_all_call`** | 同じ Hash で `cycle_all(h, K, t)` は、どの窓も最後の値が `t` 以下か（`cycAll`）を返し、出力は変わらない |
| **`Specs.HashSliceConsPredRewrite.carry_count_call`** | 同じ Hash で `carry_count(h, K)`（`0 < K`）は `g 0 > 0` なら区切りの数 `sliceLen L K`、そうでなければ 0 を返し、Hash は区切りの最初の組の値が `g 0` になる |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない（`enumr_pred_TXB`・`enumr_find_TXBS`・`enumr_count_TX` は一般化した形の系として
同じ主張で残した）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_cons_pred_rewrite.rb` を足した。CRuby と意味論は一致し、Spinel は
回す前の値のまま窓・区切りを作る差（下書き reports/2026-12-10-hash-slice-cons-stale-values.md）で出力が違う。

## 信頼する基盤

変更なし。
