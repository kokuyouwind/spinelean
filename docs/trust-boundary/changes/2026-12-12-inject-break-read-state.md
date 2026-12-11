# ブロックの値が外の状態を読む inject

docs/decisions/2026-12-12-inject-break-read-state.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `injBrkI`・`injBrkCntI`・`injBrkI_append`・`injBrkI_ok_none`・`injBrkI_const`・`injBrkCntI_const`・`injLoop_brkSI`・`injectO_brkSI`（`InjectBreakLemmas`） | ブロックの値が番号 `i` で変わる `inject`: 状態の約束 `I j` を保つなら、`injBrkVal (injBrkI g 0 init ys)` を返し、あとの状態は `I (injBrkCntI g 0 init ys)` |
| `Specs.InjectBreakReadState.weighted_until_call`・`prefix_total_call`・`weighted_until_neg_call` | tests/programs/inject_break_read_state.rb の3つのメソッドの仕様（外の数・先頭からの和を読むブロック、初期値あり・なし） |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound`。

## 主張の変更

なし。`injLoop_brkS`・`injectO_brkS` は証明を `injLoop_brkSI`・`injectO_brkSI` の系に書き換えたが、主張は同じ。
補助の補題 `injBrk_ok_none` は使われなくなったので消した（凍結した主張ではない）。

## 意味論の範囲

変えていない。

## 信頼する基盤

変わらない。
