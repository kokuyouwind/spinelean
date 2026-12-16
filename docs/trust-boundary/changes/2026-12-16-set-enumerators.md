# Set のブロックなしの Enumerator を返す形と cycle・lazy

docs/decisions/2026-12-16-set-enumerators.md

## 主張の変更

凍結した定理の主張・既存の補題の主張は変えていない。

## 意味論の範囲

Set の本体の表（`setTable`）を、Array・Range・Hash と同じ `enumrWrapM`（ブロックなしなら Enumerator）に通した。`cycle`（`enumCycleE`）を足し、
`each_slice`・`each_cons` の `sized` を Set では false にした。`lazyEE` の元に Set を足した。対象外は変わらない:
Enumerator の `size`・`inspect`。テストプログラム tests/programs/set_enumerators.rb・set_enumerators_spinel_bugs.rb。

## 信頼する基盤

変わらない。
