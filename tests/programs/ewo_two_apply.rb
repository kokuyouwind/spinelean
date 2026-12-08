# 値を2つ渡す Enumerator の count・any?・map を、配列・Range の each_with_object の Enumerator に当てはめる
# （docs/decisions/2026-12-08-ewo-pack-stops.md）

# memo（しきい値）より大きい要素の数
def ewo_count_over(xs, k)
  xs.each_with_object(k).count { |x, m| x > m }
end

# memo と等しい要素があるか
def ewo_any_eq(xs, k)
  xs.each_with_object(k).any? { |x, m| x == m }
end

# lo..up のうち memo より大きいものの数
def range_ewo_count(lo, up, k)
  (lo..up).each_with_object(k).count { |x, m| x > m }
end

# 各要素を memo で割った商。memo が 0 なら nil
def ewo_div(xs, d)
  begin
    xs.each_with_object(d).map { |x, m| x / m }
  rescue ZeroDivisionError
    nil
  end
end

puts ewo_count_over([1, 5, 3, 4], 3)
puts ewo_count_over([], 0)
p ewo_any_eq([2, 9], 9)
p ewo_any_eq([2, 9], 4)
puts range_ewo_count(1, 6, 3)
puts range_ewo_count(5, 2, 0)
p ewo_div([7, -7, 9], 2)
p ewo_div([1, 2], 0)
