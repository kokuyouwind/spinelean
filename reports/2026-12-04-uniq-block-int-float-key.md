# 下書き: uniq のブロックの値が 1 と 1.0 のとき、同じキーとみなす

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階79（2026-12-04）で、意味論の Hash のキーと uniq を Float に広げ、CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_uniq_block_int_float.rb`。
> 一覧: `reports/README.md` の束 T23。

---

## `Array#uniq { ... }` treats block values `1` and `1.0` as the same key

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
p [2, 3].uniq { |x| x > 2 ? 1 : 1.0 }
# CRuby:  [2, 3]
# Spinel: [2]
p [1, 1.0].uniq { |x| x }
# CRuby:  [1, 1.0]
# Spinel: [1]
p [1, 1.0].uniq
# CRuby:  [1, 1.0]
# Spinel: [1, 1.0]
```

`uniq` compares keys with `eql?` (CRuby's `rb_ary_uniq` puts them in a Hash), and `1.eql?(1.0)` is false.
Spinel's block form seems to compare the block values with `==`. The form without a block, `tally`, `group_by`
and Hash literals with both `1` and `1.0` as keys agree with CRuby.
