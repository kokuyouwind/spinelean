# `merge`・`update`・`merge!` のブロックが Hash を書き換える形

docs/decisions/2026-12-27-merge-block-mutation.md

## 補題と定理

足していない。

## 主張の変更

なし。

## 意味論の範囲

- Hash の `each` の途中の `clear`・`shift`・`compact!`・`select!` の仲間・`update`・`merge!`・`replace`・`rehash`（前は対象外）
- `merge` の仲間のブロックが受け手や引数の Hash を書き換える形、`hash`・`eql?` を定義したキー、トップレベルに同じ名前の def があるファイル
- `select!`・`reject!` の仲間のブロックが受け手を凍結する形（CRuby と Spinel で違う値）
- 直した誤り: 引数が受け手自身の `update` は、そこまで足した後の中身を読む。ブロックが受け手に新しいキーを足すと RuntimeError になる。`transform_keys!` のブロックが受け手を凍結しても、いまのキーは消える。
  開いた String などと、同じ名前で `&b` を受け取るクラスがあるファイルの、ブロックつきの呼び出しも直した

テストは hash_merge_block_mutation.rb・hash_merge_block_key.rb・hash_select_bang_frozen_midway.rb・opened_string_block_dual.rb と `make object-identity-check`（merges）・`make helper-check`。

## 信頼する基盤

- `harness/source_rewrite_forms.rb` の `merge_all`: ブロックつきの `merge` の仲間を書き下した関数。`quiet?` は、ファイルが定義した `hash`・`eql?` を
  何度呼んでも同じに見えるかの判定
