# 配列と Hash の each_slice・each_cons の Enumerator の any? と find のブロックを利用者の break で抜ける。
# Hash では、break で抜けても「動いている each の数」が戻り、そのあとの新しいキーの追加は RuntimeError にならない
# （docs/decisions/2026-12-11-arr-hash-slice-cons-any-break.md。find の配列・Hash の each_cons の版は arr_hash_slice_cons_find_break.rb）

# 配列の長さ n の窓のうち、先頭が u と等しい窓があれば true を返す。先に先頭が t より大きい窓に出会ったら break でその先頭を返す
def arr_cons_any_eq(a, n, t, u)
  a.each_cons(n).any? { |w| break w[0] if w[0] > t; w[0] == u }
end

# 配列を n 個ずつに区切り、先頭が u と等しい区切りがあれば true を返す。先に先頭が t より大きい区切りに出会ったら break でその先頭を返す
def arr_slice_any_eq(a, n, t, u)
  a.each_slice(n).any? { |s| break s[0] if s[0] > t; s[0] == u }
end

# Hash を n 組ずつに区切り、最初の組の値が k より大きい最初の区切りを返す。先に最初の組の値が負の区切りに出会ったら break で nil を返す。
# そのあと k をキーにして 0 を足す
def hash_slice_find_break_add(h, n, k)
  r = h.each_slice(n).find { |s| break nil if s[0][1] < 0; s[0][1] > k }
  h[k] = 0
  r
end

# Hash の長さ n の窓のうち、最初の組の値が u と等しい窓があれば true を返す。先に最初の組の値が負の窓に出会ったら break で false を返す。
# そのあと u をキーにして 0 を足す
def hash_cons_any_break_add(h, n, u)
  r = h.each_cons(n).any? { |w| break false if w[0][1] < 0; w[0][1] == u }
  h[u] = 0
  r
end

p arr_cons_any_eq([3, 1, 4, 1, 5, 9, 2], 2, 8, 4)
p arr_cons_any_eq([3, 1, 4, 1, 5, 9, 2], 3, 4, 7)
p arr_cons_any_eq([3, 1, 4, 1, 5, 9, 2], 2, 8, 7)
p arr_cons_any_eq([3, 1], 3, 0, 3)
p arr_cons_any_eq([], 1, 0, 0)
p arr_slice_any_eq([1, 2, 3, 4, 5, 6, 7], 3, 9, 4)
p arr_slice_any_eq([1, 2, 3, 4, 5, 6, 7], 3, 3, 7)
p arr_slice_any_eq([1, 2, 3, 4, 5, 6, 7], 3, 9, 2)
p arr_slice_any_eq([], 2, 0, 0)
h = { 1 => 5, 2 => 1, 3 => 7, 4 => 2, 5 => 9 }
p hash_slice_find_break_add(h, 2, 6)
p h
p hash_slice_find_break_add({ 1 => 5, 2 => 1, 3 => -1, 4 => 9 }, 2, 6)
p hash_slice_find_break_add({ 1 => 5, 2 => 9 }, 1, 6)
p hash_slice_find_break_add({}, 2, 0)
g = { 1 => 5, 2 => 7, 3 => 2 }
p hash_cons_any_break_add(g, 2, 7)
p g
p hash_cons_any_break_add({ 1 => 5, 2 => -1, 3 => 9 }, 1, 9)
p hash_cons_any_break_add({ 1 => 5, 2 => 9 }, 2, 9)
