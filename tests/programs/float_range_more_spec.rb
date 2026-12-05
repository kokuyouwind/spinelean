# 段階98: Float の Range の残りの仕様の例（lean/SpinelSem/Specs/FloatRangeMoreSpec.lean）

# a から b（Float）までの Integer の和（1..2.5 は 1 と 2 を渡す）
def int_sum(a, b)
  t = 0
  (a..b).each { |i| t += i }
  t
end

# a..b（b は Float）が 0..10 にまるごと入るか（cover? に Range を渡す）
def in10?(a, b)
  (0..10).cover?(a..b)
end

# 範囲の最小と最大（繰り返さない）
def bounds(a, b)
  (a..b).minmax
end

p int_sum(1, 4.5)
p int_sum(1, 4.0)
p int_sum(3, 2.5)
p int_sum(-2, 0.5)
p in10?(1, 2.5)
p in10?(1, 10.5)
p in10?(-1, 0.5)
p bounds(1, 2.5)
p bounds(3, 2.5)
