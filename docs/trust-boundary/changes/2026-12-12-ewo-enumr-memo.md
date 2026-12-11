# memo を書き換える each_with_object の Enumerator を広げる

docs/decisions/2026-12-12-ewo-enumr-memo.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.ArrRangeEwoMemo.range_collect_until_call` | Range の `each_with_object(m).any?` で memo に値を足していき、`break` か true で止めたときの足した数 |
| `Specs.ArrRangeEwoMemo.count_over_first_call` | 配列の `each_with_object(m).count` で、ブロックが memo に足してから `w[0]` を読む形 |
| `Specs.ArrRangeEwoMemo.range_collect_index_call` | Range の `each_with_object(m).find_index` で memo に値を足していったときの足した数 |
| `Specs.ArrRangeEwoMemo.collect_find_call` | 配列の `each_with_object(m).find` が返す組 `[x, memo]` と memo の中身 |
| `Specs.ArrRangeEwoMemo.arrIndex_take_snoc_zero` | 先頭 `i` 個に `i` 番目を足した配列の `[0]` は先頭の要素 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound`。

## 主張の変更

なし。

## 意味論の範囲

変えていない。

## 信頼する基盤

変わらない。
