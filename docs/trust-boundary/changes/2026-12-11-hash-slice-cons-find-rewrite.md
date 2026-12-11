# Hash の each_slice・each_cons の find・find_index のブロックが受け手の Hash の値を書き換える形

docs/decisions/2026-12-11-hash-slice-cons-find-rewrite.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_find_index_TXBSG`** | `find_index` の受け側を `ChunkStopsETXSG` に広げた形。元の `enumr_find_index_TXB` は同じ主張の系 |
| **`Specs.HashSliceConsFindRewrite.cycle_find_call`** | キーが `0…L-1`・値が `g j` の Hash で `cycle_find(h, K, t)`（`0 < K ≤ L`）は、窓の最後の組の書き換えたあとの値 `g ((i + (K - 1)) % K)` が `t` より大きい最初の窓（`assocConsR`）を返し、Hash は `i + 1` 個の窓の書き換えを終えたもの。見つからなければ nil で、Hash は値が `g (j % K)`。動いている `each` の数は 0 に戻る |
| **`Specs.HashSliceConsFindRewrite.cycle_find_index_call`** | 同じ Hash で `cycle_find_index(h, K, t)` は、その窓の位置を返す（見つからなければ nil） |
| **`Specs.HashSliceConsFindRewrite.carry_find_call`** | 同じ Hash（`0 < L`）で `carry_find(h, K, t)`（`0 < K`）は、`g 0 > t` なら最初の区切り（`assocSliceR`）を、そうでなければ nil を返す |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない（`enumr_find_index_TXB` は一般化した形の系として同じ主張で残した）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_cons_find_rewrite.rb` を足した。CRuby と意味論は一致し、Spinel は
回す前の値のまま窓・区切りを作る差（下書き reports/2026-12-10-hash-slice-cons-stale-values.md）で出力が違う。

## 信頼する基盤

変更なし。
