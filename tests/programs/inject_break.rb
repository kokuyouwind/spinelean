# inject・reduce のブロックを break で抜ける形（配列・Range、初期値あり・なし）
def sum_until(xs, u)
  xs.inject(0) { |a, x| break a if x > u; a + x }
end

def max_until_neg(xs)
  xs.inject { |a, x| break a if x < 0; a > x ? a : x }
end

def tri_below(n, u)
  (1..n).reduce(0) { |a, x| break a if a + x > u; a + x }
end

def first_big(xs, u)
  xs.reduce(0) { |a, x| break x if x > u; a }
end

puts sum_until([1, 2, 3, 10, 4], 5)
puts sum_until([1, 2, 3], 5)
puts sum_until([], 5)
p max_until_neg([3, 7, 2, -1, 9])
p max_until_neg([4])
p max_until_neg([])
puts tri_below(10, 12)
puts tri_below(3, 100)
puts first_big([1, 8, 2, 9], 5)
puts first_big([1, 2], 5)
