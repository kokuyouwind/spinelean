# 配列と Range の each_cons(n)・each_slice(n) の Enumerator に引数なしの with_index を重ねた Enumerator の find。
# 見つけたら組 [窓・区切り, 番号] を返し、ブロックは利用者の break で抜けてよい（docs/decisions/2026-12-11-arr-range-slice-cons-wi0-find.md）

# 配列の長さ n の窓のうち、先頭が番号と等しい最初の窓と番号の組。先に先頭が t より大きい窓に出会ったら break で nil を返す
def arr_cons_wi_find(a, n, t)
  a.each_cons(n).with_index.find { |w, i| break nil if w[0] > t; w[0] == i }
end

# 配列を n 個ずつに区切り、先頭が番号と等しい最初の区切りと番号の組。先に番号が t より大きくなったら break で nil を返す
def arr_slice_wi_find(a, n, t)
  a.each_slice(n).with_index.find { |s, i| break nil if i > t; s[0] == i }
end

# lo..hi の長さ n の窓のうち、番号が u の窓と番号の組。先に先頭が t より大きい窓に出会ったら break で nil を返す
def range_cons_wi_find(lo, hi, n, t, u)
  (lo..hi).each_cons(n).with_index.find { |w, i| break nil if w[0] > t; i == u }
end

# lo..hi を n 個ずつに区切り、番号が u 以上の最初の区切りと番号の組。先に先頭が t より大きい区切りに出会ったら break で nil を返す
def range_slice_wi_find(lo, hi, n, t, u)
  (lo..hi).each_slice(n).with_index.find { |s, i| break nil if s[0] > t; i >= u }
end

p arr_cons_wi_find([5, 3, 2, 7], 2, 9)
p arr_cons_wi_find([5, 3, 4, 7], 2, 9)
p arr_cons_wi_find([5, 3, 12, 2], 2, 9)
p arr_slice_wi_find([4, 0, 1, 9, 2, 2], 2, 5)
p arr_slice_wi_find([4, 0, 3, 9, 7, 2], 2, 5)
p arr_slice_wi_find([4, 0, 3, 9, 7, 2], 2, 1)
p range_cons_wi_find(1, 6, 2, 20, 3)
p range_cons_wi_find(1, 6, 2, 20, 9)
p range_cons_wi_find(1, 6, 3, 2, 3)
p range_slice_wi_find(1, 10, 3, 20, 2)
p range_slice_wi_find(1, 10, 3, 5, 3)
p range_slice_wi_find(5, 1, 2, 0, 0)
