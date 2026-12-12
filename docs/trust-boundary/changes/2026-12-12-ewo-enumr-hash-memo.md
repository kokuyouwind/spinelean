# memo が Hash の each_with_object の Enumerator

docs/decisions/2026-12-12-ewo-enumr-hash-memo.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.RangeArrEwoHashMemo.range_mark_until_call` | Range の `each_with_object({}).any?` で memo の Hash に組を足していき、`break` か true で止めたときの組の数 |
| `Specs.RangeArrEwoHashMemo.count_over_first_h_call` | 配列の `each_with_object({}).count` で、ブロックが `w[w.size] = x` のあと `w[0]` を読む形 |
| `Specs.RangeArrEwoHashMemo.range_mark_index_call` | Range の `each_with_object({}).find_index` で memo の Hash に組を足していったときの組の数 |
| `Specs.RangeArrEwoHashMemo.collect_find_h_call` | 配列の `each_with_object({}).find` が返す組 `[x, memo]` と memo の Hash の組 |
| `Specs.RangeArrEwoHashMemo.memoPairs_succ` | 新しいキーの `hashInsert` は組の列の末尾に足す |
| `Specs.RangeArrEwoHashMemo.memoPairs_lookup_zero` | 番号をキーにした memo の 0 番は最初に足した値 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound`。

## 主張の変更

なし。

## 意味論の範囲

変えていない。

## 信頼する基盤

変わらない。
