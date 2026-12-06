# 段階124: Enumerator を受け手にした、ブロックなしの Enumerable の呼び出しの仕様（docs/decisions/2026-12-07-enumerator-chain.md）。
# each_slice・each_cons の Enumerator の size は、受け手の Enumerator の size から数える

# 0 から n - 1 までを2つずつ組にしたときの組の数
def pair_count(n)
  n.times.each_slice(2).size
end

# 配列の each の Enumerator の、幅 k の窓の数
def window_count(a, k)
  a.each.each_cons(k).size
end

p pair_count(5), pair_count(4), pair_count(0), pair_count(-3)
p window_count([1, 2, 3, 4], 2), window_count([1], 3)
