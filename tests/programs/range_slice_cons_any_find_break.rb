# Range の each_slice・each_cons の Enumerator の any?・find のブロックを利用者の break で抜けると、any?・find はその値で止まる
# （docs/decisions/2026-12-11-range-slice-cons-any-find-break.md。all?・none? の版は range_slice_cons_all_none_break.rb）

# lo..hi の長さ n の窓に、先頭が u と等しいものがあるか。先に先頭が t より大きい窓に出会ったら break でその先頭を返す
def range_cons_any_eq(lo, hi, n, t, u)
  (lo..hi).each_cons(n).any? { |w| break w[0] if w[0] > t; w[0] == u }
end

# lo..hi を n 個ずつに区切り、先頭が u と等しい最初の区切りを返す。先に先頭が t より大きい区切りに出会ったら break で nil を返す
def range_slice_find_eq(lo, hi, n, t, u)
  (lo..hi).each_slice(n).find { |s| break nil if s[0] > t; s[0] == u }
end

p range_cons_any_eq(1, 6, 2, 20, 3)
p range_cons_any_eq(1, 6, 2, 20, 9)
p range_cons_any_eq(1, 6, 3, 2, 5)
p range_cons_any_eq(1, 6, 3, 2, 2)
p range_cons_any_eq(1, 2, 3, 0, 0)
p range_cons_any_eq(-3, 3, 4, 10, -2)
p range_slice_find_eq(1, 10, 3, 20, 7)
p range_slice_find_eq(1, 10, 3, 20, 5)
p range_slice_find_eq(1, 10, 3, 5, 10)
p range_slice_find_eq(1, 10, 3, 5, 4)
p range_slice_find_eq(5, 1, 2, 0, 0)
p range_slice_find_eq(-4, 4, 4, 10, 0)
