# Array を Hash のキーにする（docs/decisions/2026-12-20-array-keys.md）。Array の hash と eql? は要素で決まるので、
# 同じ要素の別の Array でも同じキーとして探せる。

# 格子の上の経路の数をメモ化して数える（キーは [i, j]）
def paths(i, j, memo)
  return 1 if i == 0 || j == 0
  key = [i, j]
  return memo[key] if memo.key?(key)
  memo[key] = paths(i - 1, j, memo) + paths(i, j - 1, memo)
end

memo = {}
puts paths(4, 4, memo)
puts memo.size
puts memo[[2, 3]]
puts memo.fetch([9, 9], -1)
p memo.delete([1, 1])
puts memo.size
p memo.key?([1, 1])

# 組の配列のキー、入れ子の配列と文字列の要素
h = { [1, "a"] => :x, [[2], 3] => :y }
p h[[1, "a"]]
p h[[[2], 3]]
p h[[1, "b"]]
h[[1, "a"]] = :z
p h
h.store([4], :w)
p h.keys
p({ [1] => 1, [1] => 2 })

# Hash どうしの比べ方と merge
g = { [1, "a"] => :z, [[2], 3] => :y, [4] => :w }
p h == g
p h.eql?(g)
p({ [1] => 1 } <= { [1] => 1, [2] => 2 })
p h.merge({ [4] => :v, [5] => :u })
h.update({ [[2], 3] => :t })
p h
p h.rehash.size

# tally・group_by・uniq の値が Array
p [[1, 2], [1, 2], [3]].tally
p [[1, 2], [1, 2], [3]].uniq
p (1..6).group_by { |x| [x % 2, x % 3] }
p({ a: 1, b: 2 }.tally)
p [[1, 2], [3, 4], [1, 2]].to_h { |a, b| [[a, b], a + b] }

# 配列の集合の演算
xs = [[1, 2], [3], [1, 2]]
p xs - [[3]]
p xs & [[1, 2], [5]]
p xs | [[4]]
p xs.difference([[1, 2]])
p xs.intersect?([[3]])
