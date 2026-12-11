# Range の each_cons(n)・each_slice(n) の Enumerator に with_index(off) か each_with_index を重ねた Enumerator の find_index。
# with_index(off) の番号は off から、each_with_index の番号は 0 から数える。find_index は番号ではなく 0 から数えた位置を返す。
# ブロックは利用者の break で抜けてよい（docs/decisions/2026-12-11-range-slice-cons-wi-off-index.md）

# lo..hi の長さ n の窓のうち、off から数えた番号が u 以上の最初の窓の位置。先に先頭が t より大きい窓に出会ったら break で nil を返す
def range_cons_wio_index(lo, hi, n, o, t, u)
  (lo..hi).each_cons(n).with_index(o).find_index { |w, i| break nil if w[0] > t; i >= u }
end

# lo..hi を n 個ずつに区切り、先頭が u 以上の最初の区切りの位置。先に off から数えた番号が t より大きくなったら break で nil を返す
def range_slice_wio_index(lo, hi, n, o, t, u)
  (lo..hi).each_slice(n).with_index(o).find_index { |s, i| break nil if i > t; s[0] >= u }
end

# lo..hi の長さ n の窓のうち、先頭が u の最初の窓の位置。先に番号が t より大きくなったら break で nil を返す
def range_cons_ewi_index(lo, hi, n, t, u)
  (lo..hi).each_cons(n).each_with_index.find_index { |w, i| break nil if i > t; w[0] == u }
end

# lo..hi を n 個ずつに区切り、番号が u の区切りの位置。先に先頭が t より大きい区切りに出会ったら break で nil を返す
def range_slice_ewi_index(lo, hi, n, t, u)
  (lo..hi).each_slice(n).each_with_index.find_index { |s, i| break nil if s[0] > t; i == u }
end

p range_cons_wio_index(1, 6, 2, 10, 20, 11)
p range_cons_wio_index(1, 6, 2, 10, 20, 30)
p range_cons_wio_index(1, 6, 3, -3, 2, -1)
p range_slice_wio_index(1, 10, 3, 4, 20, 10)
p range_slice_wio_index(1, 10, 3, -2, 20, 30)
p range_slice_wio_index(1, 10, 3, 0, 1, 7)
p range_cons_ewi_index(3, 9, 2, 10, 3)
p range_cons_ewi_index(3, 9, 2, 10, 20)
p range_cons_ewi_index(3, 9, 2, 1, 7)
p range_slice_ewi_index(1, 10, 3, 20, 2)
p range_slice_ewi_index(1, 10, 3, 20, 9)
p range_slice_ewi_index(1, 10, 3, 3, 2)
