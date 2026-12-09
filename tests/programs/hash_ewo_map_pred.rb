# Hash の each_with_object(memo)（ブロックなし）の Enumerator の map・any?・all?・none?。ブロックは組の配列 [k, v] と memo の
# 2つを受ける（docs/decisions/2026-12-09-hash-ewo-map-pred.md）。

# 組ごとの値と memo の和の配列
def hash_ewo_map(h, k)
  h.each_with_object(k).map { |kv, m| kv[1] + m }
end

# 値が memo より大きい組があるか
def hash_ewo_any(h, k)
  h.each_with_object(k).any? { |kv, m| kv[1] > m }
end

# どの組も値が memo より大きいか
def hash_ewo_all(h, k)
  h.each_with_object(k).all? { |kv, m| kv[1] > m }
end

# 値が memo より大きい組がないか
def hash_ewo_none(h, k)
  h.each_with_object(k).none? { |kv, m| kv[1] > m }
end

p hash_ewo_map({ 1 => 5, 2 => 1, 3 => 7 }, 3)
p hash_ewo_map({}, 3)
p hash_ewo_any({ 1 => 5, 2 => 1, 3 => 7 }, 6)
p hash_ewo_any({ 1 => 5, 2 => 1 }, 6)
p hash_ewo_all({ 1 => 5, 2 => 1, 3 => 7 }, 0)
p hash_ewo_all({ 1 => 5, 2 => 1, 3 => 7 }, 3)
p hash_ewo_none({ 1 => 5, 2 => 1 }, 6)
p hash_ewo_none({ 1 => 5, 2 => 1, 3 => 7 }, 6)
