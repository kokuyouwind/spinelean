# 配列と Hash の each_slice・each_cons の Enumerator の count・find_index・any? のブロックを利用者の break で抜ける。
# Hash では、break で抜けても「動いている each の数」が戻り、そのあとの新しいキーの追加は RuntimeError にならない
# （docs/decisions/2026-12-11-arr-hash-slice-cons-count-index-break.md）

# 配列の長さ n の窓のうち、先頭が u と等しい最初の窓の番号。先に先頭が t より大きい窓に出会ったら break でその先頭を返す
def arr_cons_index_eq(a, n, t, u)
  a.each_cons(n).find_index { |w| break w[0] if w[0] > t; w[0] == u }
end

# 配列を n 個ずつに区切り、先頭が u より小さい区切りの数。先に先頭が t より大きい区切りに出会ったら break でその先頭を返す
def arr_slice_count_lt(a, n, t, u)
  a.each_slice(n).count { |s| break s[0] if s[0] > t; s[0] < u }
end

# Hash を n 組ずつに区切り、最初の組の値が u と等しい区切りがあるか。先に最初の組の値が負の区切りに出会ったら break で nil を返す。
# そのあと u をキーにして 0 を足す
def hash_slice_any_break_add(h, n, u)
  r = h.each_slice(n).any? { |s| break nil if s[0][1] < 0; s[0][1] == u }
  h[u] = 0
  r
end

# Hash の長さ n の窓のうち、最初の組の値が k より大きい窓の数。先に最初の組の値が負の窓に出会ったら break で nil を返す。
# そのあと k をキーにして 0 を足す
def hash_cons_count_break_add(h, n, k)
  r = h.each_cons(n).count { |w| break nil if w[0][1] < 0; w[0][1] > k }
  h[k] = 0
  r
end

p arr_cons_index_eq([3, 1, 4, 1, 5, 9, 2], 2, 9, 5)
p arr_cons_index_eq([3, 1, 4, 1, 5, 9, 2], 2, 4, 9)
p arr_cons_index_eq([3, 1, 4, 1, 5, 9, 2], 3, 9, 7)
p arr_cons_index_eq([3, 1], 3, 0, 0)
p arr_cons_index_eq([], 1, 0, 0)
p arr_slice_count_lt([1, 2, 3, 4, 5, 6, 7], 3, 9, 5)
p arr_slice_count_lt([1, 2, 3, 4, 5, 6, 7], 3, 3, 7)
p arr_slice_count_lt([1, 2, 3, 4, 5, 6, 7], 2, 9, 0)
p arr_slice_count_lt([], 2, 0, 0)
h = { 1 => 5, 2 => 1, 3 => 7, 4 => 2, 5 => 9 }
p hash_slice_any_break_add(h, 2, 9)
p h
p hash_slice_any_break_add({ 1 => 5, 2 => 1, 3 => -1, 4 => 9 }, 2, 9)
p hash_slice_any_break_add({ 1 => 5, 2 => 9 }, 1, 9)
p hash_slice_any_break_add({ 1 => 5, 2 => 9 }, 1, 3)
p hash_slice_any_break_add({}, 2, 0)
g = { 1 => 5, 2 => 7, 3 => 2 }
p hash_cons_count_break_add(g, 2, 4)
p g
p hash_cons_count_break_add({ 1 => 5, 2 => -1, 3 => 9 }, 1, 4)
p hash_cons_count_break_add({ 1 => 5, 2 => 3, 3 => 9 }, 2, 4)
p hash_cons_count_break_add({}, 1, 0)
