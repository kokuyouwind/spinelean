# Hash の each_slice(k) と each_cons(k) を直接ブロックつきで呼び、ブロックの中で区切り・窓を each で回す。内の each は
# break で抜け、内のブロックの本体は、回している最中の受け手の Hash h を h[キー] で読んで、別の Hash g に Hash#[]= で書く
# （docs/decisions/2026-12-10-hash-slice-cons-inner-lookup.md）。

# 区切りごとに、値が負の組の手前まで、組のキーから、組の値で h を引いた値への対応を g に書く
def hash_slice_inner_lookup(h, k)
  g = {}
  h.each_slice(k) { |w| w.each { |kv| break if kv[1] < 0; g[kv[0]] = h[kv[1]] } }
  g
end

# 長さ k の窓ごとに、値が負の組の手前まで、組の値から、組の値で h を引いた値への対応を g に書く
def hash_cons_inner_lookup(h, k)
  g = {}
  h.each_cons(k) { |w| w.each { |kv| break if kv[1] < 0; g[kv[1]] = h[kv[1]] } }
  g
end

p hash_slice_inner_lookup({ 1 => 3, 3 => 5, 5 => -1, 7 => 1, 9 => 7 }, 2), hash_slice_inner_lookup({ 1 => 2, 2 => 1 }, 3)
p hash_slice_inner_lookup({}, 2), hash_slice_inner_lookup({ 10 => 20, 20 => -300, 30 => 10, 40 => 4 }, 3)
p hash_cons_inner_lookup({ 1 => 3, 3 => 5, 5 => -1, 7 => 1, 9 => 7 }, 2), hash_cons_inner_lookup({ 1 => 2, 2 => 1 }, 1)
p hash_cons_inner_lookup({}, 2), hash_cons_inner_lookup({ 10 => 20, 20 => -300, 30 => 10, 40 => 4 }, 3)
