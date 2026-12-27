# Set を書き換える途中で、受け手が凍結されるか Hash のキーになる形

docs/decisions/2026-12-27-set-frozen-midway.md

## 補題と定理

足していない。

## 主張の変更

なし。

## 意味論の範囲

- Set の `merge`・`subtract`・`select!`・`map!` の仲間: 引数の `each` やブロックが受け手を凍結したとき、対象外にせず、CRuby と Spinel の手順どおりの値にする
- 直した誤り: `s.merge(列挙, [9])` で、列挙の `each` が `s` を凍結するか Hash のキーにすると、違う値になっていた。キーにした後の書き換えは対象外で止める

テストは set_frozen_midway.rb と `make object-identity-check`（sets）。

## 信頼する基盤

変わらない。
