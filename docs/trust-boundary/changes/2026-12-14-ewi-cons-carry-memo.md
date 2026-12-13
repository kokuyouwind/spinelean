# 段階269: 配列・Range の each_with_index の窓の書き換えを持ち越すブロックが、ブロックの外の配列も書き換える

docs/decisions/2026-12-14-ewi-cons-carry-memo.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.EwiConsCarryMemo.consSRV_set_low` | `L` より前の番地の書き換えは `consSRV` を崩さない（`consSRVF_set_low` を `consSRV_eq_F` で写したもの） |
| `Specs.EwiConsCarryMemo.arr_ewi_cons_carry_collect_call`・`range_ewi_cons_carry_acc_index_call`・`arr_ewi_cons_carry_any_collect_call` | tests/programs/ewi_cons_carry_memo.rb の3つのメソッドの仕様 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲。

## 主張の変更

変えていない。

## 意味論の範囲

変えていない。テストプログラム tests/programs/ewi_cons_carry_memo.rb を足した（CRuby と意味論で一致。固定した版の Spinel は受けつけない）。

## 信頼する基盤

変わらない。
