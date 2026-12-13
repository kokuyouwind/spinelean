# 段階268: each_with_index の窓の組の書き換えを持ち越すブロックが、ブロックの外の配列も書き換える

docs/decisions/2026-12-14-hash-ewi-cons-carry-memo.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.HashEwiConsCarryMemo.hash_ewi_cons_carry_collect_call`・`hash_ewi_cons_carry_acc_index_call`・`hash_ewi_cons_carry_any_collect_call` | tests/programs/hash_ewi_cons_carry_memo.rb の3つのメソッドの仕様 |

新しい共通の補題はない（`consSRVF_set_low`・`hashEwiCR_loc`・`hash_ewi_cons_chunkStopsETXSGV` を使った）。
`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲。

## 主張の変更

変えていない。

## 意味論の範囲

変えていない。テストプログラム tests/programs/hash_ewi_cons_carry_memo.rb を足した（CRuby と意味論で一致。固定した版の Spinel は受けつけない）。

## 信頼する基盤

変わらない。
