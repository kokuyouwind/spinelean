# 下書き: 配列の Enumerator の size が、作ったときの長さを返す

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階123（2026-12-07）で ArithmeticSequence でない Enumerator の `size` を意味論に入れるとき、Enumerator を作ったあとに配列を書き換える形を CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_enumerator_size_snapshot.rb`。
> 束: T19・優先度: A

---

## `Enumerator#size` of an Array enumerator returns the length at creation time

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
a = [1, 2, 3]
e = a.map
a.push(4)
p e.size
s = a.each_slice(2)
a.push(5)
p s.size
# CRuby:  4, 3
# Spinel: 3, 2
```

In CRuby, `Enumerator#size` (`enumerator_size` in enumerator.c) calls the size function that the method gave to
`RETURN_SIZED_ENUMERATOR` at the time `size` is called. For an Array that is `ary_enum_length` (the current length),
and `each_slice` calls `enum_size` on the receiver again. Spinel returns the length the array had when the enumerator
was made, which is consistent with the enumerator iterating a snapshot of the array (the `next` case in the same group).

Expected: the same values as CRuby (`4`, `3`).
