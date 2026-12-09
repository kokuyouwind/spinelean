# Hash の each_with_object(memo)（ブロックなし）の Enumerator の count・uniq・select。ブロックは組の配列 [k, v] と memo の2つを受ける
# （docs/decisions/2026-12-09-hash-ewo-two.md）。select が集めるのはブロックに渡った組の配列 [[k, v], memo] そのもの。

# 値が memo より大きい組の数
def hash_ewo_count(h, k)
  h.each_with_object(k).count { |kv, m| kv[1] > m }
end

# キーが memo より大きいかどうかで分けた種類の数（0〜2）
def hash_ewo_uniq(h, k)
  h.each_with_object(k).uniq { |kv, m| kv[0] > m }.size
end

# 値が memo より大きい組と memo の組 [[k, v], memo] を集めた配列
def hash_ewo_select(h, k)
  h.each_with_object(k).select { |kv, m| kv[1] > m }
end

puts hash_ewo_count({ 1 => 5, 2 => 1, 3 => 7 }, 3)
puts hash_ewo_count({}, 0)
puts hash_ewo_uniq({ 1 => 5, 4 => 1, 3 => 7 }, 2)
puts hash_ewo_uniq({ 1 => 5 }, 2)
puts hash_ewo_uniq({}, 2)
p hash_ewo_select({ 1 => 5, 2 => 1, 3 => 7 }, 3)
p hash_ewo_select({ 1 => 5 }, 9)
