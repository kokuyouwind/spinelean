# 残っていた CRuby との食い違い3件を直す

docs/decisions/2026-12-23-enumerator-next-result.md

## 補題と定理

足していない。`next`・`peek`・`rewind`・`%next_ok` の定理は、新しい本体で証明し直した。

## 主張の変更

変えていない。

## 意味論の範囲

意味論の誤りの修正:

- 配列の `map`・`collect`・`flat_map` の Enumerator を `next` で回す途中で配列が短くなっても、StopIteration の `result` には渡した値の数だけ nil が入る
- `Array#slice!(i, n)` は、`i + n` が long をあふれると ArgumentError（凍結した配列なら FrozenError）
- `String#+` に true・false を渡したときの TypeError のメッセージは、値の名前で書く

意味論の対象外にしたもの（前は CRuby と違う値になることがあった）:

- `map` などを重ねた Enumerator（`map.with_index`・`each.map` など）の `next` で、前の `next` より配列が短くなったもの
- `reject`・`min_by`・`max_by`・`combination`・`permutation`・`repeated_combination`・`repeated_permutation` の Enumerator の `next` で、
  最初の `next` の後に配列が変わったもの

テストプログラム: `enumerator_next_result.rb`・`array_slice_bang_long.rb`・`string_plus_bool.rb`。

## 信頼する基盤

変えていない。
