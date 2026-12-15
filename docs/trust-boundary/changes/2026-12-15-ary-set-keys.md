# ArySet の要素を整数以外に広げる

docs/decisions/2026-12-15-ary-set-keys.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`eql_dispatch`**（Specs/ArySet.lean） | 要素 `Key`（Integer・ASCII の String・Symbol・nil・true・false）どうしの `eql?` は値の等しさ |
| **`str_eql`**（同） | ASCII の String の `eql?` は、要素の値と比べると値の等しさ |
| **`Key.val_inj`**・**`ints_eq_keys`**（同） | 要素から値への写しは単射、整数だけの集合は `Key.int` で写したもの |

`include_call`・`add_call`・`delete_call`・`merge_call`・`to_a_call`・`union_spec`・`intersection_spec`・`difference_spec` ほか
`Specs/ArySet.lean` の補題は、要素を `Key` にした。

## 主張の変更

凍結した定理の主張は変えていない。`Specs/ArySet.lean` の仕様は要素を `Int` から `Key` に一般化した（整数の場合は
`ints_eq_keys` で前の主張に戻る）。

## 意味論の範囲

Symbol・nil・true・false の `eql?` を足した（同一性。即値なので値の等しさ）。テストプログラム `tests/programs/ary_set.rb` に
文字列・シンボル・nil・true・false を混ぜた集合を足した（CRuby・Spinel・意味論で一致）。

## 信頼する基盤

変わらない。
