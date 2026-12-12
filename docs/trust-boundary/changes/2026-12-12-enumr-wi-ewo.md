# Enumerator に with_index を重ねてから each_with_object を重ねる

docs/decisions/2026-12-12-enumr-wi-ewo.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `wiR_mono` | `with_index` の組の関係 `wiR` はヒープの末尾に足しても保たれる |
| `Specs.ArrRangeSliceConsWiEwo.slice_wi_ewo_collect_call` | 配列の `each_slice(k).with_index(1).each_with_object(m).any?`（ブロック `\|(s, i), w\|`）で memo に区切りの先頭を足していったときの足した数 |
| `Specs.ArrRangeSliceConsWiEwo.cons_ewi_ewo_count_up_call` | 配列の `each_cons(2).each_with_index.each_with_object(m).count` で、ブロックが memo に足してから `w[i]` を読む形 |
| `Specs.ArrRangeSliceConsWiEwo.range_slice_wio_ewo_index_call` | Range の `each_slice(k).with_index(o).each_with_object(m).find_index` で memo に番号を足していったときの足した数 |
| `Specs.ArrRangeSliceConsWiEwo.range_cons_wi_ewo_find_call` | Range の `each_cons(2).with_index(1).each_with_object(m).find` が返す組 `[[窓, 1 + i], memo]` と memo の中身 |
| `Specs.ArrRangeSliceConsWiEwo.memoVals_snoc_at`・`WiWinMemoAt` | 仕様の部品 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound`。

## 主張の変更

なし。

## 意味論の範囲

変えていない。

## 信頼する基盤

変わらない（分解の引数の読み替えは docs/decisions/2026-12-02-zip-minmax.md のとおり、もとから信頼する基盤）。
