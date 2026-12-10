# Hash の each_slice(k) と each_cons(k) を直接ブロックつきで呼び、外のブロックが Hash#[]= で別の Hash g に書く
# （docs/decisions/2026-12-10-hash-slice-cons-set-hash.md）。

# 区切りごとに、最初の組のキーから区切りの長さへの対応を g に書く
def hash_slice_heads(h, k)
  g = {}
  h.each_slice(k) { |w| g[w[0][0]] = w.length }
  g
end

# 長さ k の窓ごとに、最初の組のキーから最後の組の値への対応を g に書く
def hash_cons_tails(h, k)
  g = {}
  h.each_cons(k) { |w| g[w[0][0]] = w[-1][1] }
  g
end

p hash_slice_heads({ 1 => 2, 5 => -4, 3 => 6, 7 => -8, 9 => 1 }, 2), hash_slice_heads({ 1 => 2, 3 => 4 }, 3)
p hash_slice_heads({}, 2), hash_slice_heads({ 10 => 1, 20 => -300, 30 => 3, 40 => 4 }, 3)
p hash_cons_tails({ 1 => 2, 5 => -4, 3 => 6, 7 => -8, 9 => 1 }, 2), hash_cons_tails({ 1 => 2, 3 => 4 }, 3)
p hash_cons_tails({}, 2), hash_cons_tails({ 10 => 1, 20 => -300, 30 => 3, 40 => 4 }, 1)
