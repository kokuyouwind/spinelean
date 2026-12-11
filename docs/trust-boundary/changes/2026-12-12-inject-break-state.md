# 状態を変えるブロックの inject を break で抜ける形

docs/decisions/2026-12-12-inject-break-state.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `injBrkCnt`・`injBrk_ok_none`・`injLoop_brkS`・`injectO_brkS`（`InjectBreakLemmas`） | ブロックが状態を変えてよい `inject`: 状態の約束 `I j` を保つなら、`break` の値か最後の途中の値を返し、あとの状態は `I (injBrkCnt g init ys)` |
| `Specs.InjectBreakState.seen_until_call`・`push_until_call`・`compared_until_neg_call` | tests/programs/inject_break_state.rb の3つのメソッドの仕様（外の変数を数える・外の配列に積む、初期値あり・なし） |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound`。

## 主張の変更

なし。`injLoop_brk`・`injectO_brk` は証明を `injLoop_brkS`・`injectO_brkS` の系に書き換えたが、主張は同じ。

## 意味論の範囲

変えていない。

## 信頼する基盤

変わらない。
