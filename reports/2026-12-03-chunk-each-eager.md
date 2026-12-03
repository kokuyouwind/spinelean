# 下書き: ブロックを覚えた chunk・slice_when の Enumerator の each が、先に全部の区切りを作り、区切りの配列を返す

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階60（2026-12-03）で、`.to_a` をすぐにつけない `xs.chunk { ... }.each { ... }` を CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_chunk_each_order.rb`。
> 一覧: `reports/README.md` の束 T20。

---

## `chunk { }.each { }` evaluates all chunks first and returns an Array

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
seen = []
r = [1, 2, 3, 4, 5].chunk { |x| seen << x; x / 2 }.each { |k, v| seen << [k, v] }
p seen
# CRuby:  [1, 2, [0, [1]], 3, 4, [1, [2, 3]], 5, [2, [4, 5]]]
# Spinel: [1, 2, 3, 4, 5, [0, [1]], [1, [2, 3]], [2, [4, 5]]]
p r
# CRuby:  nil
# Spinel: [[0, [1]], [1, [2, 3]], [2, [4, 5]]]

s = [1, 2, 4].slice_when { |a, b| b != a + 1 }.each { |v| }
p s
# CRuby:  nil
# Spinel: [[1, 2], [4]]
```

In CRuby, the enumerator returned by `chunk` (and `slice_when`, `chunk_while`) is lazy with respect to its block: `each`
calls the key block and the outer block alternately, one chunk at a time, and `each` returns `nil`.
Spinel computes all keys first and then passes the chunks, and `each` returns the array of chunks.
The chunks themselves are the same, so this only shows up when the key block has side effects or the value of `each` is used.

Expected: the same order of side effects and `nil` as the value of `each`, as in CRuby.
