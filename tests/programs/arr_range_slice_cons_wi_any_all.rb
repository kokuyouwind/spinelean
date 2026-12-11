# 配列・Range の each_cons(n)・each_slice(n) の Enumerator に with_index(off) か each_with_index を重ねた Enumerator の any?・all?・count。
# with_index(off) の番号は off から、each_with_index の番号は 0 から数える。
# ブロックは利用者の break で抜けてよい（docs/decisions/2026-12-11-arr-range-slice-cons-wi-any-all.md）

# 配列を n 個ずつに区切り、off から数えた番号が u の区切りがあるか。先に先頭が t より大きい区切りに出会ったら break でその番号を返す
def arr_slice_wio_any(a, n, o, t, u)
  a.each_slice(n).with_index(o).any? { |s, i| break i if s[0] > t; i == u }
end

# Range の長さ n の窓のうち、off から数えた番号が u の窓があるか。先に先頭が t より大きい窓に出会ったら break でその先頭を返す
def range_cons_wio_any(lo, hi, n, o, t, u)
  (lo..hi).each_cons(n).with_index(o).any? { |w, i| break w[0] if w[0] > t; i == u }
end

# 配列を n 個ずつに区切り、先頭が u より小さい区切りの数。先に先頭が t より大きい区切りに出会ったら break でその番号を返す
def arr_slice_ewi_count(a, n, t, u)
  a.each_slice(n).each_with_index.count { |s, i| break i if s[0] > t; s[0] < u }
end

# Range を n 個ずつに区切り、どの区切りも 0 から数えた番号が u でないか。先に先頭が t より大きい区切りに出会ったら break でその先頭を返す
def range_slice_ewi_all(lo, hi, n, t, u)
  (lo..hi).each_slice(n).each_with_index.all? { |s, i| break s[0] if s[0] > t; i != u }
end

p arr_slice_wio_any([1, 2, 3, 4, 5, 6, 7], 3, 10, 20, 12)
p arr_slice_wio_any([1, 2, 3, 4, 5, 6, 7], 3, 10, 20, 15)
p arr_slice_wio_any([1, 2, 30, 4, 5, 6, 7], 2, 10, 20, 13)
p range_cons_wio_any(1, 7, 3, 10, 20, 12)
p range_cons_wio_any(1, 7, 3, 10, 20, 30)
p range_cons_wio_any(1, 30, 4, -2, 6, 20)
p arr_slice_ewi_count([3, 1, 4, 1, 5, 9, 2], 2, 20, 5)
p arr_slice_ewi_count([3, 1, 40, 1, 5, 9], 2, 20, 4)
p range_slice_ewi_all(1, 7, 3, 20, 5)
p range_slice_ewi_all(1, 7, 3, 20, 1)
p range_slice_ewi_all(1, 30, 4, 6, 5)
