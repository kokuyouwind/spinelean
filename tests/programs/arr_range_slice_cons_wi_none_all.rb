# 配列・Range の each_cons(n)・each_slice(n) の Enumerator に with_index(off) か each_with_index を重ねた Enumerator の none?・count・all?。
# with_index(off) の番号は off から、each_with_index の番号は 0 から数える。
# ブロックは利用者の break で抜けてよい（docs/decisions/2026-12-11-arr-range-slice-cons-wi-none-all.md）

# 配列を n 個ずつに区切り、off から数えた番号が u の区切りがないか。先に先頭が t より大きい区切りに出会ったら break でその番号を返す
def arr_slice_wio_none(a, n, o, t, u)
  a.each_slice(n).with_index(o).none? { |s, i| break i if s[0] > t; i == u }
end

# Range を n 個ずつに区切り、off から数えた番号が u の区切りがないか。先に先頭が t より大きい区切りに出会ったら break でその先頭を返す
def range_slice_wio_none(lo, hi, n, o, t, u)
  (lo..hi).each_slice(n).with_index(o).none? { |s, i| break s[0] if s[0] > t; i == u }
end

# 配列の長さ n の窓のうち、先頭が u より小さい窓の数。先に先頭が t より大きい窓に出会ったら break でその番号を返す
def arr_cons_ewi_count(a, n, t, u)
  a.each_cons(n).each_with_index.count { |w, i| break i if w[0] > t; w[0] < u }
end

# 配列の長さ n の窓のどれも、off から数えた番号が u でないか。先に先頭が t より大きい窓に出会ったら break でその先頭を返す
def arr_cons_wio_all(a, n, o, t, u)
  a.each_cons(n).with_index(o).all? { |w, i| break w[0] if w[0] > t; i != u }
end

p arr_slice_wio_none([1, 2, 3, 4, 5, 6, 7], 3, 10, 20, 12)
p arr_slice_wio_none([1, 2, 3, 4, 5, 6, 7], 3, 10, 20, 15)
p arr_slice_wio_none([1, 2, 30, 4, 5, 6, 7], 2, 10, 20, 13)
p range_slice_wio_none(1, 7, 3, 10, 20, 12)
p range_slice_wio_none(1, 30, 4, -2, 6, 5)
p arr_cons_ewi_count([3, 1, 4, 1, 5, 9], 2, 20, 4)
p arr_cons_ewi_count([3, 1, 40, 1, 5, 9], 2, 20, 4)
p arr_cons_wio_all([3, 1, 4, 1, 5, 9], 2, 10, 20, 30)
p arr_cons_wio_all([3, 1, 4, 1, 5, 9], 2, 10, 20, 12)
p arr_cons_wio_all([3, 1, 40, 1, 5, 9], 2, 10, 20, 30)
