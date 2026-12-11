# Hash の each_slice・each_cons に with_index を重ねた Enumerator で、ブロックが受け手の Hash の値を書き換える形

docs/decisions/2026-12-11-hash-wi-rewrite.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`wi_chunkStopsETXSG`** | `with_index(o)` の Enumerator の `%each_pack` を、中の `%each_pack` が `ChunkStopsETXSG` を満たすときの形で述べる（`SR`・`TR` が末尾への追加で成り立ち、`SR` が推移的なとき）。元の `wi_chunkStopsET` は同じ主張の系 |
| **`chunkStopsETX_of_ETXSG`** | `SR`・`TR`・`G` が自明な `ChunkStopsETXSG` から `ChunkStopsETX`（`chunkStopsETXSG_of_ETX` の逆） |
| **`hashShape_append`** | ヒープの末尾に足しても Hash の形（`HashShape`）は変わらない |
| **`enumr_count_twoTXSG`**・**`enumr_pred_twoTXBSG`**・**`enumr_find_index_twoTXBSG`** | 値を2つ渡す Enumerator の `count`・`any?`/`all?`/`none?`・`find_index` を `ChunkStopsETXSG` に広げた形。元の `enumr_count_twoTXS`・`enumr_pred_twoTXBS`・`enumr_find_index_twoTXBS` は同じ主張の系 |
| **`Specs.HashWiRewrite.cycle_wi_count_call`** | キーが `0…L-1`・値が `g j` の Hash で `cycle_wi_count(h, K, o)`（`0 < K ≤ L`）は、窓の最後の組の書き換えたあとの値 `g ((i + (K - 1)) % K)` が `o + i` より大きい窓の数を返し、Hash は値が `g (j % K)`、動いている `each` の数は 0 に戻る |
| **`Specs.HashWiRewrite.cycle_wi_find_index_call`** | 同じ Hash で `cycle_wi_find_index(h, K, o)` は、その最初の窓の位置を返し、Hash は `i + 1` 個の窓の書き換えを終えたもの（見つからなければ nil で、Hash は値が `g (j % K)`） |
| **`Specs.HashWiRewrite.carry_wi_any_call`** | 同じ Hash で `carry_wi_any(h, K)`（`0 < K`）は、`sliceLen L K` 個の区切りのどれかで `g 0 < 1 + i` なら true、なければ false |

`#print axioms` は `chunkStopsETX_of_ETXSG` が `propext` だけ、ほかは `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない（`wi_chunkStopsET`・`enumr_count_twoTXS`・`enumr_pred_twoTXBS`・
`enumr_find_index_twoTXBS` は一般化した形の系として同じ主張で残した）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_wi_rewrite.rb` を足した。CRuby と意味論は一致し、Spinel は
回す前の値のまま窓・区切りを作る差（下書き reports/2026-12-10-hash-slice-cons-stale-values.md）で出力が違う。

## 信頼する基盤

変更なし。
