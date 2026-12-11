# 配列と Hash の each_slice・each_cons の Enumerator の find のブロックを利用者の break で抜けると、find はその値で止まる。
# Hash では、break で抜けても「動いている each の数」が戻り、そのあとの新しいキーの追加は RuntimeError にならない
# （docs/decisions/2026-12-11-arr-hash-slice-cons-find-break.md。Range の版は range_slice_cons_any_find_break.rb）

# 配列の長さ n の窓のうち、先頭が t より大きい最初の窓を返す。先に先頭が負の窓に出会ったら break で nil を返す
def arr_cons_find_gt(a, n, t)
  a.each_cons(n).find { |w| break nil if w[0] < 0; w[0] > t }
end

# 配列を n 個ずつに区切り、先頭が u と等しい最初の区切りを返す。先に先頭が負の区切りに出会ったら break で nil を返す
def arr_slice_find_eq(a, n, u)
  a.each_slice(n).find { |s| break nil if s[0] < 0; s[0] == u }
end

# Hash の長さ n の窓のうち、最初の組の値が k より大きい最初の窓を返す。先に最初の組の値が負の窓に出会ったら break で nil を返す。
# そのあと k をキーにして 0 を足す
def hash_cons_find_break_add(h, n, k)
  r = h.each_cons(n).find { |w| break nil if w[0][1] < 0; w[0][1] > k }
  h[k] = 0
  r
end

p arr_cons_find_gt([3, 1, 4, 1, 5, 9, 2], 2, 3)
p arr_cons_find_gt([3, 1, 4, 1, 5, 9, 2], 3, 8)
p arr_cons_find_gt([3, 1, -4, 1, 5, 9, 2], 2, 3)
p arr_cons_find_gt([3, 1], 3, 0)
p arr_cons_find_gt([], 1, 0)
p arr_slice_find_eq([1, 2, 3, 4, 5, 6, 7], 3, 7)
p arr_slice_find_eq([1, 2, 3, 4, 5, 6, 7], 3, 4)
p arr_slice_find_eq([1, 2, 3, -4, 5, 6, 7], 3, 7)
p arr_slice_find_eq([1, 2, 3], 2, 2)
p arr_slice_find_eq([], 2, 0)
h = { 1 => 5, 2 => 1, 3 => 7, 4 => 2 }
p hash_cons_find_break_add(h, 2, 6)
p h
p hash_cons_find_break_add({ 1 => 5, 2 => -1, 3 => 9 }, 1, 6)
p hash_cons_find_break_add({ 1 => 5, 2 => 9 }, 2, 6)
p hash_cons_find_break_add({ 1 => 5 }, 2, 0)
