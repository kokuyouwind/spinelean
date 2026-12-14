# min(n)・max(n) と配列の配列のブロックなしの sort

docs/decisions/2026-12-14-minmax-n-hash-sort.md

## 補題と定理

新しい補題はない。`enum_max_call`（EnumerableLemmas.lean）は `enumMaxM` の本体が変わったので、simp の集合に `enumToAE`・`enumPushE` を足した（主張は同じ）。

## 主張の変更

変えていない。

## 意味論の範囲

要素がどれも配列の配列の `sort`・`min`・`max`・`min(n)`・`max(n)` を扱う（`rowsOrder?`・`rowsPick?`・`rowsMinMaxN?`。厳密な全順序のときだけ。
`<=>` が nil・同じ中身の配列がある並べ替えは対象外のまま）。Enumerable の `min(n)`・`max(n)`（Hash・Struct・Enumerator）と Hash のブロックなしの `sort`。
テストプログラム `tests/programs/minmax_n_hash_sort.rb`。

## 信頼する基盤

変わらない。
