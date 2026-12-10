# spinel-bug: reports/2026-12-01-hash-map-add-key.md
# Hash の each_with_object(memo)（ブロックなし）の Enumerator の all?・none? のブロックが、回している最中の受け手の Hash h に
# 新しいキーを Hash#[]= で足そうとする。足そうとしたところで RuntimeError（can't add a new key into hash during iteration）になる。
# rescue で受けたあとは Hash の「動いている each の数」が戻っているので、同じキーを足せる
# （docs/decisions/2026-12-11-hash-ewo-pred-inner-add.md）。Spinel は回している最中でも例外にせずキーを足す。

# 組の値がどれも memo 以下か。先に負の値に出会ったら memo をキーに足そうとして RuntimeError になり、nil のまま。
# そのあと memo をキーにして 0 を足す
def all_inner_add(h, k)
  r = nil
  begin
    r = h.each_with_object(k).all? { |kv, m| h[m] = 1 if kv[1] < 0; kv[1] <= m }
  rescue RuntimeError
  end
  h[k] = 0
  r
end

# memo より大きい値の組がないか。先に負の値に出会ったら memo をキーに足そうとして RuntimeError になり、nil のまま。
# そのあと memo をキーにして 0 を足す
def none_inner_add(h, k)
  r = nil
  begin
    r = h.each_with_object(k).none? { |kv, m| h[m] = 1 if kv[1] < 0; kv[1] > m }
  rescue RuntimeError
  end
  h[k] = 0
  r
end

h = { 1 => 5, 2 => -1, 3 => 7 }
p all_inner_add(h, 6)
p h
p all_inner_add({ 1 => 5, 2 => 9, 3 => -1 }, 6)
p all_inner_add({ 1 => 5, 2 => 1 }, 6)
p all_inner_add({}, 0)
g = { 1 => 5, 2 => -1, 3 => 7 }
p none_inner_add(g, 6)
p g
p none_inner_add({ 1 => 5, 2 => 9, 3 => -1 }, 6)
p none_inner_add({ 1 => 5, 2 => 1 }, 6)
p none_inner_add({}, 0)
