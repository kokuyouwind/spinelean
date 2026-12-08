# Hash の each_slice(k)・each_cons(k) を with_index を挟まずに直接ブロックつきで呼び、ブロックの中で区切り・窓を each で回す。
# 内の each は break で抜けてよい（docs/decisions/2026-12-08-hash-slice-cons-direct.md）。

# 区切りごとに、前から組の値を足し、キーが m を超える組に来たらその区切りの残りを飛ばす（内の each を break で抜ける）
def hash_slice_vals_upto(h, k, m)
  t = 0
  h.each_slice(k) { |s| s.each { |kv| break if kv[0] > m; t += kv[1] } }
  t
end

# 前から m 個の窓について窓の組のキーを全部足し、m 個を足したら外の each_cons を break で抜ける
def hash_cons_keys_first(h, k, m)
  c = 0
  t = 0
  h.each_cons(k) do |w|
    break if c >= m
    c += 1
    w.each { |kv| t += kv[0] }
  end
  t
end

p hash_slice_vals_upto({ 1 => 2, 5 => 4, 3 => 6, 7 => 8, 2 => 10 }, 2, 4), hash_slice_vals_upto({ 1 => 2, 3 => 4 }, 3, 0)
p hash_slice_vals_upto({}, 2, 1), hash_slice_vals_upto({ 1 => 1, 2 => 20, 3 => 300, 4 => 4000 }, 3, 10)
p hash_cons_keys_first({ 1 => 2, 3 => 4, 5 => 6, 7 => 8, 9 => 10 }, 2, 2), hash_cons_keys_first({ 1 => 2, 3 => 4 }, 3, 5)
p hash_cons_keys_first({ 10 => 1, 20 => 2, 30 => 3, 40 => 4 }, 3, 0), hash_cons_keys_first({ 10 => 1, 20 => 2, 30 => 3, 40 => 4 }, 3, 9)
