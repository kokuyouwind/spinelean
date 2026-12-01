# 段階18: 配列・Range・Hash の map・select（filter）・reject・sum（docs/decisions/2026-12-01-map-select-sum.md）
xs = [3, 1, 4, 1, 5, 9, 2, 6]
puts xs.sum
puts xs.sum(100)
puts xs.sum { |x| x * x }
puts xs.sum(-1) { |x| x }
puts [].sum
evens = xs.select { |x| x % 2 == 0 }
puts evens.size
puts evens[0]
puts evens[2]
odds = xs.filter { |x| x % 2 == 1 }
puts odds.size
small = xs.reject { |x| x > 3 }
puts small.size
puts small[3]
puts xs.map { |x| x + 1 }.sum
puts (1..10).sum
puts (1...10).sum
puts (1..10).sum(5)
puts (-5..3).sum
puts (5..1).sum
puts (1..4).sum { |i| i * 10 }
puts (1..20).select { |i| i % 7 == 0 }.size
puts (1..20).reject { |i| i > 2 }[1]
puts (1..6).filter { |i| i % 2 == 1 }.sum
h = {1 => 10, 2 => 20, 3 => 30, 4 => 40}
ys = h.map { |k, v| k * v }
puts ys.size
puts ys[3]
big = h.select { |k, v| v > 15 }
puts big.size
puts big[2]
puts big.key?(1)
puts big.fetch(4)
puts big[99] == nil
fl = h.filter { |k, v| k % 2 == 1 }
puts fl.size
rj = h.reject { |k, v| k % 2 == 1 }
puts rj.size
puts rj[4]
puts h.sum { |k, v| v }
puts h.sum(1000) { |k, v| k }
s = {"a" => 1, "bb" => 2, "ccc" => 3}
puts s.select { |k, v| k.length >= 2 }.size
puts s.map { |k, v| k.length + v }.sum
puts s.sum { |k, v| v * 2 }
x = xs.select { |v| break 77 if v == 4; true }
puts x
y = xs.map { |v| next 0 if v == 1; v }
puts y.sum
z = h.select { |k, v| break k * 100 if k == 3; true }
puts z
puts [9223372036854775807, 1, -1].sum(-1)
