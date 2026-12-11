# 配列と Range の each_cons(n)・each_slice(n) の Enumerator に with_index(off) を重ねた Enumerator の find と find_index。
# 番号は off から数える。find は組 [窓・区切り, off + 番号] を返し、find_index は 0 から数えた位置を返す。
# ブロックは利用者の break で抜けてよい（docs/decisions/2026-12-11-arr-range-slice-cons-wi-off-find.md）

# 配列の長さ n の窓のうち、先頭が off から数えた番号と等しい最初の窓と番号の組。先に先頭が t より大きい窓に出会ったら break で nil を返す
def arr_cons_wio_find(a, n, o, t)
  a.each_cons(n).with_index(o).find { |w, i| break nil if w[0] > t; w[0] == i }
end

# 配列を n 個ずつに区切り、先頭が off から数えた番号と等しい最初の区切りの位置。先に番号が t より大きくなったら break で nil を返す
def arr_slice_wio_index(a, n, o, t)
  a.each_slice(n).with_index(o).find_index { |s, i| break nil if i > t; s[0] == i }
end

# lo..hi の長さ n の窓のうち、off から数えた番号が u の窓と番号の組。先に先頭が t より大きい窓に出会ったら break で nil を返す
def range_cons_wio_find(lo, hi, n, o, t, u)
  (lo..hi).each_cons(n).with_index(o).find { |w, i| break nil if w[0] > t; i == u }
end

# lo..hi を n 個ずつに区切り、off から数えた番号が u 以上の最初の区切りと番号の組。先に先頭が t より大きい区切りに出会ったら break で nil を返す
def range_slice_wio_find(lo, hi, n, o, t, u)
  (lo..hi).each_slice(n).with_index(o).find { |s, i| break nil if s[0] > t; i >= u }
end

p arr_cons_wio_find([2, 4, 7, 9], 2, 3, 20)
p arr_cons_wio_find([5, 3, 2], 2, 0, 20)
p arr_cons_wio_find([2, 30, 7, 9], 2, 5, 20)
p arr_slice_wio_index([4, 0, 6, 9, 2, 2], 2, 5, 9)
p arr_slice_wio_index([4, 0, 3, 9, 7, 2], 2, 5, 9)
p arr_slice_wio_index([4, 0, 3, 9, 7, 2], 2, -1, 0)
p range_cons_wio_find(1, 6, 2, 10, 20, 12)
p range_cons_wio_find(1, 6, 2, 10, 20, 30)
p range_cons_wio_find(1, 6, 3, -3, 2, -1)
p range_slice_wio_find(1, 10, 3, 4, 20, 6)
p range_slice_wio_find(1, 10, 3, -2, 20, 9)
p range_slice_wio_find(1, 10, 3, 0, 3, 2)
