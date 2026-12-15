# Array の cycle・repeated_combination・repeated_permutation・to_h

docs/decisions/2026-12-15-array-cycle-combination.md

## 補題と定理

新しい補題・定理はない。

## 主張の変更

凍結した定理の主張・既存の補題の主張は変えていない。

## 意味論の範囲

Array の `cycle`（ブロックあり・なし）、`repeated_combination`・`repeated_permutation`（ブロックあり・なし）、`to_h`（ブロックあり・なし）と、
ブロックなしの `combination`・`permutation`（Enumerator）。メソッドは `aryMoreMethods`（`builtinEnumTable` の Array の表）、Enumerator は
`enumrKinds` の最後に足した。対象外: Integer でない n（`cycle` は nil も可）、long に収まらない n、2^24 を越える
`repeated_combination`・`repeated_permutation` の n、`to_ary` を持つ要素の `to_h`。
テストプログラム tests/programs/array_cycle_combination.rb、ランダムな差分テスト harness/array_comb_check.rb（make check の array-comb-check）。

## 信頼する基盤

`harness/ast.rb`: `ARRAY_MORE_METHODS`（`repeated_combination`・`repeated_permutation`）を `BUILTIN_ENUM_SENDS` に足した。
