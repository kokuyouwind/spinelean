# inject・reduce のブロックを break で抜ける形

docs/decisions/2026-12-12-inject-break.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `injBrk`・`injBrkVal`・`injBrk_append`・`injLoop_brk`・`injectO_brk`（`InjectBreakLemmas`） | 状態を変えないブロックが値を返すか `break` で抜ける `inject` は、`break` の値か最後の途中の値を返し、状態を変えない |
| `Specs.InjectBreak.sum_until_call`・`max_until_neg_call`・`tri_below_call`・`first_big_call` | tests/programs/inject_break.rb の4つのメソッドの仕様（配列・Range、初期値あり・なし） |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound`。

## 主張の変更

なし。既存の定理は変えていない（`injectO_pure` もそのまま）。

## 意味論の範囲

変えていない。

## 信頼する基盤

変わらない。
