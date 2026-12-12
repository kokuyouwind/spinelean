# 受け手が Hash で memo も Hash の each_with_object の Enumerator（docs/decisions/2026-12-12-hash-ewo-hash-memo.md）。
# range_arr_ewo_hash_memo.rb の受け手の Range・配列を Hash にした形。ブロックは組 kv と memo の Hash w を受け取り、
# memo の Hash にキーがどれも違う組を足す（受け手の Hash のキーか、その時点の memo の数）

# Hash の組をキーのまま memo に写していき、値が t より大きい組を写したら止まる（any? が true）。先に値が負の組に出会ったら
# 写さずに break で nil を返す。最後に memo の組の数を返す
def hash_copy_until(h, t)
  m = {}
  h.each_with_object(m).any? { |kv, w| break nil if kv[1] < 0; w[kv[0]] = kv[1]; kv[1] > t }
  m.size
end

# 値をその時点の memo の数をキーにして足してから memo の 0 番（最初の組の値）と比べ、それより大きい値の組を数える。
# 先に値が負の組に出会ったら break で -1 を返す
def hash_count_over_first_h(h)
  m = {}
  h.each_with_object(m).count { |kv, w| break -1 if kv[1] < 0; w[w.size] = kv[1]; kv[1] > w[0] }
end

# Hash の組をキーのまま memo に写していき、キーが u の組を写したら止まる（find_index）。先に値が t より大きい組に出会ったら
# 写さずに break で nil を返す。最後に memo の組の数を返す
def hash_copy_index(h, u, t)
  m = {}
  h.each_with_object(m).find_index { |kv, w| break nil if kv[1] > t; w[kv[0]] = kv[1]; kv[0] == u }
  m.size
end

# キーをその時点の memo の数をキーにして足していき、値が t より大きい組を足したら止まって [組, memo] を返す（find）。
# 先に値が負の組に出会ったら break で nil を返す
def hash_keys_find(h, t)
  m = {}
  h.each_with_object(m).find { |kv, w| break nil if kv[1] < 0; w[w.size] = kv[0]; kv[1] > t }
end

h = { 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }
g = { 1 => 3, 2 => 9, 3 => -1, 4 => 7 }
e = {}
p hash_copy_until(h, 9)
p hash_copy_until(h, 3)
p hash_copy_until(g, 99)
p hash_copy_until(e, 0)
p hash_count_over_first_h(h)
p hash_count_over_first_h(g)
p hash_count_over_first_h(e)
p hash_copy_index(h, 3, 9)
p hash_copy_index(h, 3, 3)
p hash_copy_index(h, 7, 9)
p hash_keys_find(h, 3)
p hash_keys_find(h, 9)
p hash_keys_find(g, 5)
p hash_keys_find(e, 5)
