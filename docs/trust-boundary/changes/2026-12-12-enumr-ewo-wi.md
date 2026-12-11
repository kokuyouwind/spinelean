# Enumerator に重ねた each_with_object に with_index を重ね、分解の引数で受ける

docs/decisions/2026-12-12-enumr-ewo-wi.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.ArrRangeSliceConsEwoWi.slice_wi_collect_call` | 配列の `each_slice(k).each_with_object(m).with_index(1).any?`（ブロック `\|(s, w), i\|`）で memo に区切りの先頭を足していったときの足した数 |
| `Specs.ArrRangeSliceConsEwoWi.cons_ewi_count_up_call` | 配列の `each_cons(2).each_with_object(m).each_with_index.count` で、ブロックが memo に足してから `w[i]` を読む形 |
| `Specs.ArrRangeSliceConsEwoWi.range_slice_wio_index_call` | Range の `each_slice(k).each_with_object(m).with_index(o).find_index` で memo に番号を足していったときの足した数 |
| `Specs.ArrRangeSliceConsEwoWi.range_cons_wi_find_call` | Range の `each_cons(2).each_with_object(m).with_index(1).find` が返す組 `[[窓, memo], 1 + i]` と memo の中身 |
| `Specs.ArrRangeSliceConsEwoWi.ewoRF_get'`・`memoVals_snoc_at` | 仕様の部品 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound`。

## 主張の変更

なし。

## 意味論の範囲

変えていない。

## 信頼する基盤

変わらない（分解の引数の読み替えは docs/decisions/2026-12-02-zip-minmax.md のとおり、もとから信頼する基盤）。
