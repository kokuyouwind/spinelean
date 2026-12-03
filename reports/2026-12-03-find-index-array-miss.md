# 下書き: 配列を値に渡した find_index が、見つからないと TypeError になる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階75（2026-12-03）で、意味論に `Array#==` を足し、`Hash#find_index([k, v])` を CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_find_index_array_miss.rb`。
> 一覧: `reports/README.md` の束 T21。

---

## `find_index(ary)` raises TypeError when no element matches

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
x = [[1, 2]].find_index([3])
puts x.nil?
# CRuby:  true
# Spinel: no implicit conversion from nil to integer (TypeError)

h = { 1 => 2 }
y = h.find_index([3, 4])
puts y.nil?
# CRuby:  true
# Spinel: no implicit conversion from nil to integer (TypeError)
```

When an element matches, both return the index (`[[1, 2]].find_index([1, 2])` is `0`).
With a non-array value (`["a"].find_index("b")`) or with a block (`[[1, 2]].find_index { |e| e == [3] }`), Spinel returns `nil` as CRuby does.

Expected: `find_index` returns `nil` when no element is `==` to the argument.
