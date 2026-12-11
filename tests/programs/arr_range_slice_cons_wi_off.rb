# 配列と Range の each_cons(n)・each_slice(n) の Enumerator に with_index(off) か each_with_index を重ねた Enumerator の any?・find・all?・count。
# with_index(off) の番号は off から、each_with_index の番号は 0 から数え、ブロックは利用者の break で抜けてよい
# （docs/decisions/2026-12-11-arr-range-slice-cons-wi-off.md）

# 配列の長さ n の窓のうち、先頭が off から数えた番号と等しい窓があるか。先に先頭が t より大きい窓に出会ったら break でその先頭を返す
def arr_cons_wio_any(a, n, o, t)
  a.each_cons(n).with_index(o).any? { |w, i| break w[0] if w[0] > t; w[0] == i }
end

# 配列を n 個ずつに区切り、先頭が番号と等しい最初の区切りと番号の組。先に番号が t より大きくなったら break で nil を返す
def arr_slice_ewi_find(a, n, t)
  a.each_slice(n).each_with_index.find { |s, i| break nil if i > t; s[0] == i }
end

# lo..hi の長さ n の窓の番号がどれも u と違うか。先に先頭が t より大きい窓に出会ったら break でその番号を返す
def range_cons_ewi_all(lo, hi, n, t, u)
  (lo..hi).each_cons(n).each_with_index.all? { |w, i| break i if w[0] > t; i != u }
end

# lo..hi を n 個ずつに区切り、off から数えた番号が u より小さい区切りの数。先に先頭が t より大きい区切りに出会ったら break でその先頭を返す
def range_slice_wio_count(lo, hi, n, o, t, u)
  (lo..hi).each_slice(n).with_index(o).count { |s, i| break s[0] if s[0] > t; i < u }
end

p arr_cons_wio_any([2, 4, 7], 2, 2, 9)
p arr_cons_wio_any([5, 3, 2, 7], 2, 3, 9)
p arr_cons_wio_any([5, 3, 12, 2], 2, -1, 9)
p arr_slice_ewi_find([4, 0, 1, 9, 2, 2], 2, 5)
p arr_slice_ewi_find([4, 0, 3, 9, 7, 2], 2, 5)
p arr_slice_ewi_find([4, 0, 3, 9, 7, 2], 2, 1)
p range_cons_ewi_all(1, 6, 2, 20, 3)
p range_cons_ewi_all(1, 6, 2, 20, 9)
p range_cons_ewi_all(1, 6, 3, 2, 3)
p range_slice_wio_count(1, 10, 3, 5, 20, 7)
p range_slice_wio_count(1, 10, 3, -2, 5, 9)
p range_slice_wio_count(5, 1, 2, 4, 0, 0)
