# 配列の each_slice(k) を直接ブロックつきで呼び、ブロックの中で区切りを each で回す。内の each は値を持つ break で抜け、
# 外はその値を使う。区切りの要素は組ではなく整数（docs/decisions/2026-12-10-arr-slice-break-val.md）。

# 区切りごとに、前から要素を足し、負の要素に来たらその要素の2倍を break で返す。返った値も足す
# （回し切ると each は区切りの配列を返すので足さない）
def arr_slice_break_neg(a, k)
  t = 0
  a.each_slice(k) do |s|
    x = s.each { |y| break y * 2 if y < 0; t += y }
    t += x if x.is_a?(Integer)
  end
  t
end

p arr_slice_break_neg([1, 2, -3, 4, 5, -6, 7], 3), arr_slice_break_neg([1, 2, 3], 2)
p arr_slice_break_neg([], 2), arr_slice_break_neg([-1, 10, 20, -30, 40], 5)
