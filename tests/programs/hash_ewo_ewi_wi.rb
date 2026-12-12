# Hash の each_with_object・each_with_index の Enumerator に with_index・each_with_index・each_with_object を重ね、
# ブロックの分解の引数で組と memo と番号を受け取る（docs/decisions/2026-12-12-hash-ewo-ewi-wi.md）。
# hash_slice_cons_ewo_wi.rb の区切り・窓を、Hash の組そのものにした形

# Hash の値を memo に足していき、その値が t + i（i は 1 から数える番号）より大きい組を足したら止まる（any? が true）。
# 先に値が負の組に出会ったら足さずに break で nil を返す。最後に足した数を返す
def hash_ewo_wi_collect(h, t)
  m = []
  h.each_with_object(m).with_index(1).any? { |(kv, w), i| break nil if kv[1] < 0; w << kv[1]; kv[1] > t + i }
  m.size
end

# 値を memo に足してから memo の最初の値と比べ、それより大きい値の組を数える。先に値が負の組に出会ったら break で -1 を返す
def hash_ewi_ewo_count(h)
  m = []
  h.each_with_index.each_with_object(m).count { |(kv, i), w| break -1 if kv[1] < 0; w << kv[1]; kv[1] > w[0] }
end

# 番号（o から数える）を memo に足していき、値が u の組で止まる（find_index）。
# 先に値が t より大きい組に出会ったら足さずに break で nil を返す。最後に足した数を返す
def hash_wi_ewo_index(h, o, u, t)
  m = []
  h.each.with_index(o).each_with_object(m).find_index { |(kv, i), w| break nil if kv[1] > t; w << i; kv[1] == u }
  m.size
end

# 値を memo に足していき、その値が t より大きい組を足したら止まって組 [[組, memo], 番号] を返す（find）。
# 先に値が負の組に出会ったら break で nil を返す
def hash_ewo_ewi_find(h, t)
  m = []
  h.each_with_object(m).each_with_index.find { |(kv, w), i| break nil if kv[1] < 0; w << kv[1]; kv[1] > t }
end

h = { 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }
g = { 1 => 3, 2 => 9, 3 => -1, 4 => 7 }
p hash_ewo_wi_collect(h, 0)
p hash_ewo_wi_collect(h, 9)
p hash_ewo_wi_collect(g, 99)
p hash_ewi_ewo_count(h)
p hash_ewi_ewo_count(g)
p hash_wi_ewo_index(h, 10, 5, 9)
p hash_wi_ewo_index(h, 0, 5, 3)
p hash_ewo_ewi_find(h, 3)
p hash_ewo_ewi_find(h, 9)
p hash_ewo_ewi_find(g, 99)
