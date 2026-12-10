# spinel-bug: reports/2026-12-01-hash-map-add-key.md
# Hash の each_slice(k) と each_cons(k) を直接ブロックつきで呼び、内の each のブロックが回している最中の受け手の Hash h に
# 新しいキーを Hash#[]= で足そうとする。足そうとしたところで RuntimeError（can't add a new key into hash during iteration）になる。
# rescue で受けたあとは Hash の「動いている each の数」が戻っているので、同じキーを足せる
# （docs/decisions/2026-12-10-hash-slice-cons-inner-add.md）。Spinel は each_slice・each_cons の中でも例外にせずキーを足す。

# 区切りごとに、値が負の組に来たら抜け、そうでなければ :last をキーに組のキーを足そうとする。足そうとしたら false
def hash_slice_inner_add(h, k)
  added = true
  begin
    h.each_slice(k) { |w| w.each { |kv| break if kv[1] < 0; h[:last] = kv[0] } }
  rescue RuntimeError
    added = false
  end
  h[:last] = 0
  added
end

# 長さ k の窓ごとに、値が負の組に来たら抜け、そうでなければ :last をキーに組の値を足そうとする。足そうとしたら false
def hash_cons_inner_add(h, k)
  added = true
  begin
    h.each_cons(k) { |w| w.each { |kv| break if kv[1] < 0; h[:last] = kv[1] } }
  rescue RuntimeError
    added = false
  end
  h[:last] = 0
  added
end

h = { 1 => -2, 3 => 4, 5 => -6, 7 => 8 }
p hash_slice_inner_add(h, 2), h
g = { 1 => -2, 3 => 4, 5 => -6, 7 => 8 }
p hash_slice_inner_add(g, 1), g
p hash_slice_inner_add({}, 2), hash_slice_inner_add({ 1 => 2 }, 3)
# 組が k 個以上あって満ちていない最後の区切りは each の後で渡すので、そこでは足せる
r = { 1 => -2, 3 => -4, 5 => 6 }
p hash_slice_inner_add(r, 2), r
c = { 1 => -2, 3 => -4, 5 => 6 }
p hash_cons_inner_add(c, 2), c
d = { 1 => -2, 3 => 4, 5 => 6 }
p hash_cons_inner_add(d, 2), d
p hash_cons_inner_add({ 1 => 2 }, 2), hash_cons_inner_add({ 1 => 2, 3 => 4 }, 2)
