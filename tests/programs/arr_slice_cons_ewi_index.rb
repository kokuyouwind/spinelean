# 配列の each_cons(n)・each_slice(n) の Enumerator に with_index(off) か each_with_index を重ねた Enumerator の find_index。
# with_index(off) の番号は off から、each_with_index の番号は 0 から数える。find_index は番号ではなく 0 から数えた位置を返す。
# ブロックは利用者の break で抜けてよい（docs/decisions/2026-12-11-arr-slice-cons-ewi-index.md）

# 配列の長さ n の窓のうち、off から数えた番号が u 以上の最初の窓の位置。先に先頭が t より大きい窓に出会ったら break で nil を返す
def arr_cons_wio_index(a, n, o, t, u)
  a.each_cons(n).with_index(o).find_index { |w, i| break nil if w[0] > t; i >= u }
end

# 配列の長さ n の窓のうち、先頭が u の最初の窓の位置。先に番号が t より大きくなったら break で nil を返す
def arr_cons_ewi_index(a, n, t, u)
  a.each_cons(n).each_with_index.find_index { |w, i| break nil if i > t; w[0] == u }
end

# 配列を n 個ずつに区切り、番号が u の区切りの位置。先に先頭が t より大きい区切りに出会ったら break で nil を返す
def arr_slice_ewi_index(a, n, t, u)
  a.each_slice(n).each_with_index.find_index { |s, i| break nil if s[0] > t; i == u }
end

p arr_cons_wio_index([3, 1, 4, 1, 5, 9], 2, 10, 20, 12)
p arr_cons_wio_index([3, 1, 4, 1, 5, 9], 2, 10, 20, 30)
p arr_cons_wio_index([3, 1, 40, 1, 5, 9], 3, -3, 20, 0)
p arr_cons_ewi_index([2, 7, 1, 8, 2, 8], 2, 10, 8)
p arr_cons_ewi_index([2, 7, 1, 8, 2, 8], 2, 10, 5)
p arr_cons_ewi_index([2, 7, 1, 8, 2, 8], 2, 1, 2)
p arr_cons_ewi_index([2, 7, 1, 8, 2, 8], 2, 1, 8)
p arr_slice_ewi_index([1, 2, 3, 4, 5, 6, 7], 3, 20, 2)
p arr_slice_ewi_index([1, 2, 3, 4, 5, 6, 7], 3, 20, 5)
p arr_slice_ewi_index([1, 2, 30, 4, 5, 6, 7], 2, 20, 3)
