# Hash の each_slice・each_cons に重ねた each_with_object の Enumerator で memo を書き換える

docs/decisions/2026-12-12-hash-slice-cons-ewo.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`hash_slice_ewo_chunkStopsETX`**・**`hash_cons_ewo_chunkStopsETX`** | Hash の `each_slice(n)`・`each_cons(n)` の Enumerator に重ねた `each_with_object(g)` の Enumerator の `%each_pack` は `i` 番目に組 `[区切り・窓, g]` を渡す（回しているあいだだけ Hash の番地を書き換える。HashSliceConsEwoLemmas.lean） |
| `assocSliceR_atL`・`assocConsR_atL` | 区切り・窓の `t` 番目の組の配列と、その番地が `L0` 以上であること |
| **`Specs.HashSliceConsEwoMemo.hash_slice_collect_until_call`** | Hash の `each_slice(k).each_with_object(m).any?` で memo に区切りの最初の値を足していく。足した数を返し、Hash は元のまま |
| **`Specs.HashSliceConsEwoMemo.hash_cons_count_over_first_call`** | Hash の `each_cons(2).each_with_object(m).count` で、ブロックが memo に足してから `w[0]` を読む |
| **`Specs.HashSliceConsEwoMemo.hash_slice_collect_index_call`** | Hash の `each_slice(k).each_with_object(m).find_index` |
| **`Specs.HashSliceConsEwoMemo.hash_cons_find_call`** | Hash の `each_cons(2).each_with_object(m).find` が返す組 `[窓, memo]`（`HashWinMemoAt`） |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。

## 意味論の範囲

変えていない。テストプログラム tests/programs/hash_slice_cons_ewo_memo.rb を足した（CRuby・Spinel・意味論で一致する）。

## 信頼する基盤

変わらない。
