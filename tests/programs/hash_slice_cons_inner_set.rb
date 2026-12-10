# Hash の each_slice(k) と each_cons(k) を直接ブロックつきで呼び、ブロックの中で区切り・窓を each で回す。内の each は
# break で抜け、内のブロックの本体は Hash#[]= で別の Hash g に書く（docs/decisions/2026-12-10-hash-slice-cons-inner-set.md）。

# 区切りごとに、前から組のキーから値への対応を g に書き、値が負の組に来たらその区切りを抜ける
def hash_slice_inner_set(h, k)
  g = {}
  h.each_slice(k) { |w| w.each { |kv| break if kv[1] < 0; g[kv[0]] = kv[1] } }
  g
end

# 長さ k の窓ごとに、前から組の値からキーへの対応を g に書き、値が負の組に来たらその窓を抜ける
def hash_cons_inner_set(h, k)
  g = {}
  h.each_cons(k) { |w| w.each { |kv| break if kv[1] < 0; g[kv[1]] = kv[0] } }
  g
end

p hash_slice_inner_set({ 1 => 2, 5 => -4, 3 => 6, 7 => -8, 9 => 1 }, 2), hash_slice_inner_set({ 1 => 2, 3 => 4 }, 3)
p hash_slice_inner_set({}, 2), hash_slice_inner_set({ 10 => 1, 20 => -300, 30 => 3, 40 => 4 }, 3)
p hash_cons_inner_set({ 1 => 2, 5 => -4, 3 => 6, 7 => -8, 9 => 1 }, 2), hash_cons_inner_set({ 1 => 2, 3 => 2 }, 1)
p hash_cons_inner_set({}, 2), hash_cons_inner_set({ 10 => 1, 20 => -300, 30 => 3, 40 => 4 }, 3)
