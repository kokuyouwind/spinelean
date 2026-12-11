# Range の each_slice・each_cons と、each_with_index・with_index の Enumerator の find_index のブロックを利用者の break で抜けると、
# find_index はその値で止まる（docs/decisions/2026-12-11-range-ewi-find-index-break.md。配列・Hash の区切り・窓の版は
# arr_hash_slice_cons_count_index_break.rb）

# lo..hi の長さ n の窓のうち、先頭が u と等しい最初の窓の番号。先に先頭が t より大きい窓に出会ったら break でその先頭を返す
def range_cons_index_eq(lo, hi, n, t, u)
  (lo..hi).each_cons(n).find_index { |w| break w[0] if w[0] > t; w[0] == u }
end

# lo..hi を n 個ずつに区切り、先頭が u と等しい最初の区切りの番号。先に先頭が t より大きい区切りに出会ったら break で nil を返す
def range_slice_index_eq(lo, hi, n, t, u)
  (lo..hi).each_slice(n).find_index { |s| break nil if s[0] > t; s[0] == u }
end

# 配列の要素のうち t 以上の最初のものの番号。先に負の要素に出会ったら break でその要素を返す
def ewi_index_at_least(xs, t)
  xs.each_with_index.find_index { |x, i| break x if x < 0; x >= t }
end

# lo..hi の要素のうち u と等しい最初のものの番号。1 から数えた番号が t より大きくなったら break で nil を返す
def range_wi_index_eq(lo, hi, t, u)
  (lo..hi).each.with_index(1).find_index { |x, i| break nil if i > t; x == u }
end

p range_cons_index_eq(1, 6, 2, 20, 3)
p range_cons_index_eq(1, 6, 2, 20, 9)
p range_cons_index_eq(1, 6, 3, 2, 5)
p range_cons_index_eq(1, 6, 3, 2, 2)
p range_cons_index_eq(1, 2, 3, 0, 0)
p range_cons_index_eq(-3, 3, 4, 10, -2)
p range_slice_index_eq(1, 10, 3, 20, 7)
p range_slice_index_eq(1, 10, 3, 20, 5)
p range_slice_index_eq(1, 10, 3, 5, 10)
p range_slice_index_eq(1, 10, 3, 5, 4)
p range_slice_index_eq(5, 1, 2, 0, 0)
p range_slice_index_eq(-4, 4, 4, 10, 0)
p ewi_index_at_least([3, 1, 4, 1, 5, 9], 5)
p ewi_index_at_least([3, 1, 4, 1, 5, 9], 10)
p ewi_index_at_least([3, 1, -4, 1, 5, 9], 5)
p ewi_index_at_least([3, 1, -4, 1, 5, 9], 2)
p ewi_index_at_least([], 0)
p range_wi_index_eq(1, 5, 10, 4)
p range_wi_index_eq(1, 5, 10, 9)
p range_wi_index_eq(1, 5, 2, 4)
p range_wi_index_eq(1, 5, 4, 4)
p range_wi_index_eq(5, 1, 0, 0)
p range_wi_index_eq(-3, 3, 10, 0)
