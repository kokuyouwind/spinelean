# Hash の each_slice(k) と each_cons(k) を直接ブロックつきで呼び、外のブロックが回している最中の受け手の Hash h を h[キー] で読んで、
# 別の Hash g に Hash#[]= で書く（docs/decisions/2026-12-10-hash-slice-cons-lookup-hash.md）。

# 区切りごとに、最初の組のキーから、区切りの最後の組のキーで h を引いた値への対応を g に書く
def hash_slice_lookup_hash(h, k)
  g = {}
  h.each_slice(k) { |w| g[w[0][0]] = h[w[-1][0]] }
  g
end

# 長さ k の窓ごとに、最後の組のキーから、窓の最初の組のキーで h を引いた値への対応を g に書く
def hash_cons_lookup_hash(h, k)
  g = {}
  h.each_cons(k) { |w| g[w[-1][0]] = h[w[0][0]] }
  g
end

p hash_slice_lookup_hash({ 1 => 2, 5 => -4, 3 => 6, 7 => -8, 9 => 1 }, 2), hash_slice_lookup_hash({ 1 => 2, 3 => 4 }, 3)
p hash_slice_lookup_hash({}, 2), hash_slice_lookup_hash({ 10 => 1, 20 => -300, 30 => 3, 40 => 4 }, 3)
p hash_cons_lookup_hash({ 1 => 2, 5 => -4, 3 => 6, 7 => -8, 9 => 1 }, 2), hash_cons_lookup_hash({ 1 => 2, 3 => 4 }, 3)
p hash_cons_lookup_hash({}, 2), hash_cons_lookup_hash({ 10 => 1, 20 => -300, 30 => 3, 40 => 4 }, 1)
