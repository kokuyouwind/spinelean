# Hash の each_with_object の Enumerator に each_slice を重ねる

docs/decisions/2026-12-12-enumr-slice-fresh.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `ChunkStopsETXM`・`chunkStopsETX_of_ETXM`・`chunkStopsETXM_mono_R`（`TmpWriteFreshProtocol`） | 値の関係にその回の始まりのヒープの長さを足した約束ごとと、`ChunkStopsETX` への戻し方 |
| `hash_ewo_pack_stopsETXIM`・`hashEwoR_le`（`HashEwoLemmas`） | Hash の `each_with_object` の Enumerator の `%each_pack` を `ChunkStopsETXM` の形で言ったもの |
| `SliceInvV.updT`・`slice_blk_stepEQH`・`heldSliceR`・`enumr_each_slice_stopsETXM`・`enumr_slice_enumr_chunkStopsETX`・`hashEwoR_stab`・`hash_ewo_slice_chunkStopsETX`・`heldEwo_at`（`EnumrSliceFreshLemmas`） | 新しい値を渡す Enumerator に重ねた `each_slice(n)` の Enumerator と、Hash の `each_with_object` への当てはめ |
| `Specs.HashEwoSliceMemo.hash_ewo_slice_collect_until_call`・`hash_ewo_slice_count_over_first_call`・`hash_ewo_slice_collect_index_call`・`hash_ewo_slice_find_call`・`HashSliceMemoAt.stab` | tests/programs/hash_ewo_slice_memo.rb の4つのメソッドの仕様 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound`。

## 主張の変更

凍結した定理は変えていない。補題を2つ強めた（どちらも既存の使い方が系として従う）。

- `slice_blk_runEQH`: 前提 `hY` に `j = i / n →` を足し（呼ぶ側の `slice_blk_stepEQ` は `rfl` を渡す）、`ok` の結論に
  「`i % n + 1 < n` なら `%r` の値は呼ぶ前と同じ」を足した。前提の足し方は `hY` の中の仮定を増やす向きなので、渡す側の義務は軽くなる
- `hash_ewo_pack_stopsETXI`: 主張は前と同じ。中身を `hash_ewo_pack_stopsETXIM` に移し、その系にした

## 意味論の範囲

変えていない。

## 信頼する基盤

変わらない。
