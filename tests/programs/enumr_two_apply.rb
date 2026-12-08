# 値を2つ渡す Enumerator の count・any? を、配列の each の with_index(off) と Range の each_with_index に当てはめる
# （docs/decisions/2026-12-08-enumerator-two-uniq.md）

# 要素が添字（off から数える）と等しい位置の数
def wi_count_fixed(xs, o)
  xs.each.with_index(o).count { |x, i| x == i }
end

# 要素が添字（off から数える）と等しい位置があるか
def wi_any_fixed(xs, o)
  xs.each.with_index(o).any? { |x, i| x == i }
end

# lo..up のうち k より大きいものの数
def range_ewi_count(lo, up, k)
  (lo..up).each_with_index.count { |x, i| x > k }
end

puts wi_count_fixed([1, 5, 3, 4], 1)
puts wi_count_fixed([0, 0], 5)
p wi_any_fixed([2, 9], 2)
p wi_any_fixed([], 0)
puts range_ewi_count(1, 6, 3)
puts range_ewi_count(5, 2, 0)
