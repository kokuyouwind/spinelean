# 段階19: count・min・max・sort・inject（reduce）（docs/decisions/2026-12-01-count-sort-inject.md）
xs = [3, 1, 4, 1, 5, 9, 2, 6]
puts xs.count
puts xs.count(1)
puts xs.count(7)
puts xs.count { |x| x > 2 }
puts xs.min
puts xs.max
s = xs.sort
puts s.size
puts s[0]
puts s[7]
puts xs[0]
s.push(0)
puts xs.size
puts xs.inject { |a, x| a + x }
puts xs.inject(10) { |a, x| a - x }
puts xs.reduce(1) { |a, x| a * x }
puts xs.reduce { |a, x| a > x ? a : x }
e = []
puts e.min == nil
puts e.max == nil
puts e.inject { |a, x| a + x } == nil
puts e.inject(5) { |a, x| a + x }
puts e.sort.size
puts e.count
r = (1..10)
puts r.count
puts r.count { |x| x % 3 == 0 }
puts r.min
puts r.max
puts (1...10).max
puts (1...10).count
puts (5..1).min == nil
puts (5..1).max == nil
puts (3...3).max == nil
puts (5..1).count
puts r.inject { |a, x| a * x }
puts r.reduce(1) { |a, x| a * x }
puts (-3..3).inject(0) { |a, x| a + x * x }
puts (7..7).inject { |a, x| a - x }
h = {1 => 2, 3 => 4, 5 => 6}
puts h.count
puts h.count { |k, v| v > 2 }
puts ["a", "b", "a"].count("a")
puts [nil, true, nil].count(nil)
puts [-5, 10, -20].min
puts [-5, 10, -20].max
puts [9223372036854775807, 1, -9223372036854775807].max
