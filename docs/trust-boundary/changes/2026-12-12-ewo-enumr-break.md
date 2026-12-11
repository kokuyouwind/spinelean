# 配列・Range の each_with_object の Enumerator を break で抜ける

docs/decisions/2026-12-12-ewo-enumr-break.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.ArrRangeEwoBreak.arr_ewo_any_brk_call`・`arr_ewo_count_brk_call`・`range_ewo_index_brk_call`・`range_ewo_all_brk_call` | 配列・Range の `each_with_object(k)` の Enumerator の `any?`・`count`・`find_index`・`all?` を利用者の `break` で抜ける仕様 |
| `Specs.ArrRangeEwoBreak.collect_until_call` | memo の配列に要素を足していくブロックを `break` か `any?` の true で止めたときの、足した数 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound`。

## 主張の変更

なし。

## 意味論の範囲

変えていない。

## 信頼する基盤

変わらない。
