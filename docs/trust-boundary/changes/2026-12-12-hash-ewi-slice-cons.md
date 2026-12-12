# Hash の each_with_index の Enumerator に each_slice・each_cons を重ねる

docs/decisions/2026-12-12-hash-ewi-slice-cons.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `hash_ewi_pack_stopsETXIM`・`hashEwiR_le`（`HashEwiPackLemmas`） | Hash の `each_with_index` の Enumerator の `%each_pack` を `ChunkStopsETXM` で。渡す配列がその回の始まりより後ろにある |
| `hashEwiR_stab`・`hash_ewi_slice_chunkStopsETX`・`heldEwi_at`・`hash_ewi_cons_chunkStopsETX`・`heldEwiC_at`（`HashEwiSliceConsLemmas`） | `h.each_with_index.each_slice(n)`・`each_cons(n)` の Enumerator の `%each_pack` と、区切り・窓の中身 |
| `Specs.HashEwiSliceCons.hash_ewi_slice_any_call`・`hash_ewi_slice_find_call`・`hash_ewi_cons_count_up_call`・`hash_ewi_cons_index_call` | tests/programs/hash_ewi_slice_cons.rb の4つのメソッドの仕様（窓の2番目の組を読む形を含む） |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲（`heldEwi_at`・`heldEwiC_at` は `propext`・`Quot.sound` だけ）。

## 主張の変更

凍結した定理は変えていない。補題を1つ強めた（既存の使い方が系として従う）。

- `hash_ewi_pack_stopsETXI` の中身を `hash_ewi_pack_stopsETXIM` に移し、その系にした（主張は前のまま）。`hash_ewi_pack_stopsETXIM` は
  `ChunkStopsETX` を `ChunkStopsETXM` に、値の関係 `hashEwiR es L0` を「その回の始まりのヒープの長さ `M` で `hashEwiR es M`、かつ
  `L0 ≤ M`」にした

## 意味論の範囲

変えていない。

## 信頼する基盤

変わらない。
