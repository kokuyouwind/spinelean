# 段階101: Array#first(n)・last(n) の仕様の例（lean/SpinelSem/Specs/ArrayFirstLast.lean）

# 前から n 個と、残り（後ろから size - n 個）に分ける
def split_at(xs, n)
  [xs.first(n), xs.last(xs.size - n)]
end

# 先頭の k 個と末尾の k 個
def ends(xs, k)
  [xs.first(k), xs.last(k)]
end

a = [1, 2, 3, 4, 5]
p split_at(a, 2)
p split_at(a, 0)
p split_at(a, 5)
p split_at([], 0)
p ends(a, 2)
p ends(a, 9)
p ends(["x"], 0)
p a
begin
  split_at(a, 6)
rescue ArgumentError => e
  puts e.message
end
