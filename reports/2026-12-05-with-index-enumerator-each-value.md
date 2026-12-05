# 下書き: `map.with_index(off)` の Enumerator の `each { ... }` がブロックの値を使わない

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階103（2026-12-05）で、`with_index(offset)` の Enumerator の `each` を意味論に足すとき、ブロックの値を使う
> メソッド（`map` など）を覚えた Enumerator を CRuby と Spinel で比べた（意味論ではこの形はまだ対象外）。
> テスト: `tests/programs/map_with_index_each.rb`（段階105 で意味論に入れた形。`weighted_stored`）。
> 一覧: `reports/README.md` の束 T18。

---

## `ary.map.with_index(1).each { ... }` returns the elements instead of the block values

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
e = [1, 2, 3].map.with_index(1)
r = e.each { |x, i| x * i }
p r
# CRuby:  [1, 4, 9]
# Spinel: [1, 2, 3]
```

In CRuby, `each` on the Enumerator returned by `map.with_index(1)` runs `map` with the block, so the result is the Array of the
block values. Spinel returns the elements of the receiver. `[1, 2, 3].map.with_index(1) { |x, i| x * i }` (the block given to
`with_index` directly) gives `[1, 4, 9]` in both, so passing the block to `with_index` is a workaround.

Expected: `[1, 4, 9]`, as in CRuby.
