# 下書き: Array#reverse_each が、ブロックが縮めた配列の範囲の外の要素を渡す

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階115（2026-12-06）で Array の `reverse_each`（ブロックつき・ブロックなし）を意味論に入れるとき、ブロックが配列を縮める形を CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_array_reverse_each_shrink.rb`。
> 一覧: `reports/README.md` の束 T10。

---

## `Array#reverse_each` yields stale indices after the block shrinks the receiver

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
b = [1, 2, 3, 4]
b.reverse_each { |x| p x; (b.pop; b.pop) if x == 4 }
c = [5, 6, 7]
c.reverse_each { |x| p x; c.pop; c.pop; c.pop }
# CRuby:  4, 2, 1, 7
# Spinel: 4, 0, 2, 1, 7, 0, 0
```

In CRuby, `rb_ary_reverse_each` (array.c) reads the length again after each `yield`, and when the array became shorter
than the next index it continues from the new end (`if (nlen < len) len = nlen;`). Spinel keeps the index it started
with, so it reads past the end of the shrunk array and yields `0` (or `nil` for an Array of String) for the removed
slots.

When the block does not shrink the receiver, the results are the same.

Expected: the same values as CRuby (`4`, `2`, `1`, `7`).
