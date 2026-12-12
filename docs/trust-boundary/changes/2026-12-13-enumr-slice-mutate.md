# 段階260: 区切りの配列をブロックが書き換える `each_slice`

docs/decisions/2026-12-13-enumr-slice-mutate.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `slice_blk_runEQH`（`EnumrSliceNextLemmas`）・`slice_blk_stepEQH`（`EnumrSliceFreshLemmas`） | 区切りが満ちなかった回にヒープで書き換えるのは組み立てかけの区切りの配列だけ、を結論に足した |
| `enumr_each_slice_stopsETXM`（`EnumrSliceFreshLemmas`） | 前提 `hWt`（利用者のブロックが書き換えるのは呼び出しより前の番地だけ）を外した |
| `hash_ewo_slice_chunkStopsETX`・`hash_ewi_slice_chunkStopsETX`・`arr_ewi_slice_chunkStopsETX`・`range_ewi_slice_chunkStopsETX` | 同じく `hWt` を外した |
| `Specs.HashEwoSliceMutate.hash_ewo_slice_last_any_call`・`hash_ewo_slice_double_count_call`・`hash_ewo_slice_key_index_call`・`hash_ewo_slice_dup_find_call`・`heldEwo_not_pair`・`HashSliceDupAt.stab` | tests/programs/hash_ewo_slice_mutate.rb の4つのメソッドの仕様 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲。

## 主張の変更

凍結した主張は変えていない。既存の補題の主張は強めただけ（前提を外す・結論を足す）。

- `slice_blk_runEQH`: 成功の場合の最後の結論 `i % n + 1 < n → (%r が同じ)` を `i % n + 1 < n → (%r が同じ) ∧ HeapUpd (%r の番地) s.heap s'.heap` に
- `slice_blk_stepEQH`: 同じく `i % n + 1 < n → (∀ E' F', …) ∧ HeapUpd (%r の番地) s.heap s'.heap` に
- `enumr_each_slice_stopsETXM`・`hash_ewo_slice_chunkStopsETX`・`hash_ewi_slice_chunkStopsETX`・`arr_ewi_slice_chunkStopsETX`・
  `range_ewi_slice_chunkStopsETX`: 前提 `hWt : ∀ j, W j → j < h.length` を外した。前の主張は `hWt` を捨てれば従う

呼んでいた仕様（`Specs/HashEwoSliceMemo`・`Specs/HashEwiSliceCons`・`Specs/ArrRangeEwiSliceCons`）は、渡していた `hWt` の引数を消しただけ。

## 意味論の範囲

変えていない。テストプログラム tests/programs/hash_ewo_slice_mutate.rb を足した（CRuby・Spinel・意味論で一致）。

## 信頼する基盤

変わらない。
