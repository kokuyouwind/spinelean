# 配列の each_cons(k) と Range の each_slice(k) を直接ブロックつきで呼び、ブロックの中で窓・区切りを each で回す。内の each は
# 値を持つ break で抜け、外はその値を使う（docs/decisions/2026-12-10-arr-cons-break-val.md）。

# 窓ごとに、前から要素を足し、負の要素に来たらその要素の2倍を break で返す。返った値も足す
# （回し切ると each は窓の配列を返すので足さない）
def arr_cons_break_neg(a, k)
  t = 0
  a.each_cons(k) do |w|
    x = w.each { |y| break y * 2 if y < 0; t += y }
    t += x if x.is_a?(Integer)
  end
  t
end

# lo..hi を k 個ずつに区切り、区切りごとに同じことをする
def range_slice_break_neg(lo, hi, k)
  t = 0
  (lo..hi).each_slice(k) do |s|
    x = s.each { |y| break y * 2 if y < 0; t += y }
    t += x if x.is_a?(Integer)
  end
  t
end

p arr_cons_break_neg([1, 2, -3, 4, 5, -6, 7], 3), arr_cons_break_neg([1, 2, 3], 4)
p arr_cons_break_neg([], 2), arr_cons_break_neg([-1, 10, 20, -30, 40], 2)
p range_slice_break_neg(-4, 6, 3), range_slice_break_neg(1, 7, 2)
p range_slice_break_neg(3, 2, 2), range_slice_break_neg(-2, -1, 5)
