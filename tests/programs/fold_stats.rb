# 段階19（count・min・max・sort・inject）の目標プログラム。定理は lean/SpinelSem/Specs/FoldStats.lean。
# docs/decisions/2026-12-01-count-sort-inject.md

# t 以上の要素の数
def count_at_least(xs, t)
  xs.count { |x| x >= t }
end

# 最大と最小の差（空なら 0）
def spread(xs)
  if xs.size == 0
    0
  else
    xs.max - xs.min
  end
end

# 小さい順に並べたときの真ん中の要素
def median(xs)
  s = xs.sort
  s[s.size / 2]
end

# n の階乗
def fact(n)
  (1..n).inject(1) { |a, x| a * x }
end

# inject で書いた最大値
def my_max(xs)
  xs.inject { |a, x| a > x ? a : x }
end

xs = [3, 1, 4, 1, 5, 9, 2, 6]
puts count_at_least(xs, 4)
puts spread(xs)
puts median(xs)
puts fact(10)
puts fact(0)
puts my_max(xs)
puts my_max(xs) == xs.max
puts spread([])
