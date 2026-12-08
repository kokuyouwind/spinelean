# 値を2つ渡す Enumerator の uniq・select を、配列・Range の each_with_object の Enumerator に当てはめる。
# 値を1つ渡す Enumerator の uniq の一般の仕様も、Range の each の Enumerator に当てはめる
# （docs/decisions/2026-12-08-ewo-uniq-select.md）。uniq のブロックと select のブロックは要素と memo の2つを受ける。
# select が集めるのはブロックに渡った組の配列 [x, memo] そのもの。

# memo より大きいかどうかで分けた種類の数（0〜2）
def ewo_uniq_gt(xs, k)
  xs.each_with_object(k).uniq { |x, m| x > m }.size
end

# lo..up を memo より大きいかどうかで分けた種類の数
def range_ewo_uniq(lo, up, k)
  (lo..up).each_with_object(k).uniq { |x, m| x > m }.size
end

# memo より大きい要素と memo の組 [x, memo] を集めた配列
def ewo_select_gt(xs, k)
  xs.each_with_object(k).select { |x, m| x > m }
end

# lo..up のうち memo より大きいものと memo の組を集めた配列
def range_ewo_select(lo, up, k)
  (lo..up).each_with_object(k).select { |x, m| x > m }
end

# lo..up の each の Enumerator（値を1つ渡す）を、memo より大きいかどうかで uniq した種類の数
def range_each_uniq(lo, up, k)
  (lo..up).each.uniq { |x| x > k }.size
end

puts ewo_uniq_gt([1, 5, 3, 4], 3)
puts ewo_uniq_gt([1, 2], 3)
puts ewo_uniq_gt([], 0)
puts range_ewo_uniq(1, 6, 3)
puts range_ewo_uniq(5, 2, 0)
p ewo_select_gt([1, 5, 3, 4], 3)
p ewo_select_gt([], 0)
p range_ewo_select(1, 6, 3)
p range_ewo_select(1, 6, 9)
puts range_each_uniq(1, 6, 3)
puts range_each_uniq(1, 6, 9)
puts range_each_uniq(5, 2, 0)
