# Range の Enumerator の all?・none? のブロックを利用者の break で抜けると、all?・none? はその値で止まる
# （docs/decisions/2026-12-11-range-all-none-break.md。配列の Enumerator の版は enumr_all_none_break.rb）

# lo..hi の要素がどれも u と違うか。先に t より大きい要素に出会ったら break でその添字を返す
def range_ewi_all_ne(lo, hi, t, u)
  (lo..hi).each_with_index.all? { |x, i| break i if x > t; x != u }
end

# lo..hi の要素に u と等しいものがないか。1 から数えた番号が t より大きくなったら break で nil を返す
def range_wi_none_eq(lo, hi, t, u)
  (lo..hi).each.with_index(1).none? { |x, i| break nil if i > t; x == u }
end

p range_ewi_all_ne(1, 5, 10, 9)
p range_ewi_all_ne(1, 5, 10, 3)
p range_ewi_all_ne(1, 5, 3, 9)
p range_ewi_all_ne(1, 5, 3, 4)
p range_ewi_all_ne(5, 1, 0, 0)
p range_ewi_all_ne(-3, 3, 0, -1)
p range_wi_none_eq(1, 5, 10, 9)
p range_wi_none_eq(1, 5, 10, 3)
p range_wi_none_eq(1, 5, 2, 4)
p range_wi_none_eq(1, 5, 2, 2)
p range_wi_none_eq(5, 1, 0, 0)
p range_wi_none_eq(-3, 3, 0, -3)
