# 段階267: 窓の組の書き換えを持ち越すブロックが memo も書き換える

docs/decisions/2026-12-13-hash-ewo-cons-carry-memo.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`consSRVF_set_low`**（`EnumrConsCarryMemoLemmas`） | 値の関係が番地 `M` 以上の中身だけで決まるとき、`consSRVF` が成り立つヒープの、呼び出しより前の番地を書き換えても `consSRVF` が成り立つ |
| `Specs.HashEwoConsCarryMemo.hash_ewo_cons_carry_collect_call`・`hash_ewo_cons_carry_acc_index_call`・`hash_ewo_cons_carry_any_collect_call`（と `preSums`・`accSum`・`visitLen` とその等式） | tests/programs/hash_ewo_cons_carry_memo.rb の3つのメソッドの仕様 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲。

## 主張の変更

変えていない。

## 意味論の範囲

変えていない。テストプログラム tests/programs/hash_ewo_cons_carry_memo.rb を足した（CRuby・Spinel・意味論で一致）。

## 信頼する基盤

変わらない。
