# 下書き: 端のない Range のブロックなしの each_slice・map・each

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階123（2026-12-07）で ArithmeticSequence でない Enumerator の `size` を意味論に入れるとき、端のない Range の Enumerator を CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_endless_range_enumerator.rb`。
> 束: T29・優先度: S

---

## Enumerators of endless and beginless ranges: `each_slice(n).size`, `map` and `each`

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
p (1..).each_slice(2).size
e = (..5).each
p :made
begin
  p e.size
rescue TypeError => ex
  p ex.message
end
p (1..).map.size
# CRuby:  Infinity, :made, "can't iterate from NilClass", Infinity
# Spinel: nil, then "can't iterate from NilClass (TypeError)" at `(..5).each`
#         (with the second part removed, `(1..).map` raises NoMethodError "undefined method 'map' for an instance of Range")
```

In CRuby, `enum_each_slice_size` (enum.c) returns the receiver's size as is when it is infinite, so
`(1..).each_slice(2).size` is `Infinity` (`(1..).each.size` is `Infinity` in Spinel too). `Range#each` without a block
returns a sized enumerator without checking the beginning; the `TypeError` comes from `range_size` when `size` is called.
`(1..).map` without a block returns an enumerator (`Enumerable#map`).

Expected: the same values as CRuby.
