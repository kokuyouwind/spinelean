# 下書き: Hash と include Enumerable のクラスの `uniq { ... }` が、ブロックを呼ぶ前に要素を全部読む

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階92（2026-12-05）で、ブロックが受け手そのものを書き換える `uniq` を CRuby と Spinel で比べた。
> テスト: `tests/programs/uniq_receiver_mut.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T10。include Enumerable の形は束 T15（each を最後まで回してから効く）と同じ原因とみられる。

---

## `uniq { ... }` on a Hash or an Enumerable class reads every element before calling the block

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
h = {1 => 10, 2 => 20, 3 => 30}
p h.uniq { |k, v| h[k + 1] = 0 if h.key?(k + 1); v }
# CRuby:  [[1, 10], [2, 0]]
# Spinel: [[1, 10], [2, 20], [3, 30]]

h = {1 => 10, 2 => 20}
begin
  p h.uniq { |k, v| h[k + 100] = v; v }
rescue RuntimeError => e
  p e.message
end
p h
# CRuby:  "can't add a new key into hash during iteration"
#         {1 => 10, 2 => 20}
# Spinel: [[1, 10], [2, 20]]
#         {1 => 10, 2 => 20, 101 => 10, 102 => 20}

class Bag
  include Enumerable
  def initialize(xs) = @xs = xs
  def each = @xs.each { |x| yield x }
  def pop = @xs.pop
end
b = Bag.new([1, 2, 1, 3, 2])
p b.uniq { |x| b.pop; x }
# CRuby:  [1, 2]
# Spinel: [1, 2, 3]
```

CRuby's `Enumerable#uniq` (`enum_uniq`) calls the block from inside `each`, so a block that changes the receiver
affects what `each` yields next: `Hash#each` reads the current value of each entry, raises `RuntimeError` when a new
key is added during iteration, and `Array#each` re-reads the length.
Spinel seems to collect all elements first and then call the block, so the changes are not seen and no
`RuntimeError` is raised.

A related case: adding keys inside `Hash#map` (already reported as not raising) loops without end when the new key
depends on the old one, for example `h.map { |k, v| h[k + 100] = v; v }` (CRuby raises `RuntimeError` on the first call).

Expected: the same results as CRuby (the block runs while `each` iterates).
