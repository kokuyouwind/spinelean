# 段階18（map・select・reject・sum）の目標プログラム。定理は lean/SpinelSem/Specs/EnumStats.lean。
# docs/decisions/2026-12-01-map-select-sum.md

# 二乗の和
def sum_squares(xs)
  xs.sum { |x| x * x }
end

# t 以上の要素だけを残した新しい配列
def at_least(xs, t)
  xs.select { |x| x >= t }
end

# t より小さい要素だけを残した新しい配列
def below(xs, t)
  xs.reject { |x| x >= t }
end

# 値が t 以上の組だけを残した Hash の、値の合計
def total_at_least(h, t)
  h.select { |k, v| v >= t }.sum { |k, v| v }
end

# 1 から n までの和
def triangle(n)
  (1..n).sum
end

xs = [3, 1, 4, 1, 5, 9, 2, 6]
puts sum_squares(xs)
big = at_least(xs, 4)
puts big.size
puts big.sum
puts below(xs, 4).sum
h = {1 => 10, 2 => 20, 3 => 30}
puts total_at_least(h, 15)
puts h.map { |k, v| k * v }.sum
puts triangle(100)
puts triangle(0)
