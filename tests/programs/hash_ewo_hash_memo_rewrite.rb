# 受け手が Hash で memo も Hash の each_with_object の Enumerator で、ブロックが memo の同じキーに2度以上書く形
# （docs/decisions/2026-12-12-hash-ewo-hash-memo-rewrite.md）。hash_ewo_hash_memo.rb のキーがどれも違う形を、キーが受け手の組の
# 値やキーの余りで、あるキーの組は値だけを置き換える形に広げる

# 組のキーの k で割った余りをキーにして組の値を memo に書いていき、値が t より大きい組を書いたら止まる（any? が true）。先に値が
# 負の組に出会ったら書かずに break で nil を返す。最後に memo の組の数（書いた組のキーの余りの違うものの数）を返す
def hash_mod_until(h, k, t)
  m = {}
  h.each_with_object(m).any? { |kv, w| break nil if kv[1] < 0; w[kv[0] % k] = kv[1]; kv[1] > t }
  m.size
end

# 組の値の偶奇ごとに既定値 0 の memo で数え、同じ偶奇の値の組が前にもあった組を数える。先に値が負の組に出会ったら break で -1 を返す
def hash_parity_seen_count(h)
  m = Hash.new(0)
  h.each_with_object(m).count { |kv, w| break -1 if kv[1] < 0; r = kv[1] % 2; w[r] += 1; w[r] > 1 }
end

# 組の値の 3 で割った余りをキーにして組のキーを memo に書いていき、余りが 3 通りそろった位置を返す（find_index）。先に値が負の組に
# 出会ったら break で nil を返す
def hash_residues_index(h)
  m = {}
  h.each_with_object(m).find_index { |kv, w| break nil if kv[1] < 0; w[kv[1] % 3] = kv[0]; w.size == 3 }
end

# 組の値の偶奇をキーにして組のキーを memo に書いていき（後の組が前の組を置き換える）、値が t より大きい組を書いたら止まって
# [組, memo] を返す（find）。先に値が負の組に出会ったら break で nil を返す
def hash_parity_last_find(h, t)
  m = {}
  h.each_with_object(m).find { |kv, w| break nil if kv[1] < 0; w[kv[1] % 2] = kv[0]; kv[1] > t }
end

h = { 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }
g = { 1 => 3, 2 => 9, 3 => -1, 4 => 7 }
r = { 3 => 6, 4 => 1, 5 => 8, 6 => 2 }
e = {}
p hash_mod_until(h, 2, 9)
p hash_mod_until(h, 3, 3)
p hash_mod_until(g, 2, 99)
p hash_mod_until(e, 2, 0)
p hash_parity_seen_count(h)
p hash_parity_seen_count(g)
p hash_parity_seen_count(e)
p hash_residues_index(r)
p hash_residues_index(h)
p hash_residues_index(g)
p hash_parity_last_find(h, 3)
p hash_parity_last_find(h, 9)
p hash_parity_last_find(g, 5)
p hash_parity_last_find(e, 5)
