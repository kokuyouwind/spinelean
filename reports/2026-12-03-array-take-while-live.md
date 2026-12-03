# 下書き: Array#take_while・drop_while が、ブロックが書き換えた配列ではなく渡した要素を集める

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階68（2026-12-03）で Array の `take_while`・`drop_while` を意味論に入れるとき、ブロックが配列を書き換える形を CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_array_take_while_live.rb`。
> 一覧: `reports/README.md` の束 T10。

---

## `Array#take_while` / `Array#drop_while` ignore writes the block makes to the receiver

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
b = [3, 4, 5]
p b.take_while { |x| b[0] = 9; x < 5 }   # CRuby: [9, 4]     Spinel: [3, 4]
e = [1, 2, 3]
p e.drop_while { |x| e[0] = 9; false }   # CRuby: [9, 2, 3]  Spinel: [1, 2, 3]
```

In CRuby, `rb_ary_take_while` / `rb_ary_drop_while` (array.c) only look for the first index `i` whose block value is falsy,
and then return `rb_ary_subseq(ary, 0, i)` / `rb_ary_drop(ary, i)` from the array as it is at that moment. Spinel seems to
collect the yielded elements (like `Enumerable#take_while`), so writes made by the block are not seen and the result differs silently.

When the block does not modify the receiver, the results are the same.

Expected: the same values as CRuby (`[9, 4]` and `[9, 2, 3]`).
