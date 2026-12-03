# 段階59: ブロックなしの each_with_index の Enumerator を next で回す。
# Enumerator は要素と添字の組を毎回新しい配列 [x, i] にして渡すので、next のたびにヒープが伸びる。
# ヒープが伸びてよい形の next の一般の仕様（段階55）と、each_with_index の Enumerator がその前提を満たすことから、
# どんな Integer の配列でも「要素 × 添字」の和になることを証明する。値を渡す find_index(obj) の仕様も証明する
# （lean/SpinelSem/Specs/EachWithIndexEnum.lean）
def idx_sum(xs)
  e = xs.each_with_index
  t = 0
  loop do
    pair = e.next
    t += pair[0] * pair[1]
  end
  t
end

def range_pairs(a, b)
  e = (a..b).each_with_index
  r = []
  loop do
    pair = e.next
    r << pair[0] + pair[1]
  end
  r
end

def position(xs, n)
  xs.find_index(n)
end

p idx_sum([3, 1, 4])
p idx_sum([])
p idx_sum([5, -2, 7])
p range_pairs(5, 8)
p range_pairs(3, 1)
p position([10, 20, 30, 20], 20)
p position([10, 20, 30], 5)
