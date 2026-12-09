# 配列の each_cons(k) と Range の each_cons(k) を直接ブロックつきで呼び、ブロックの中で窓を each で回す。内の each は
# 値を持つ break で抜け、内のブロックの本体は外の配列に要素を積む（docs/decisions/2026-12-10-cons-break-push.md）。

# 窓ごとに、前から要素を r に積み、負の要素に来たらその要素の2倍を break で返す。返った値も積む
# （回し切ると each は窓の配列を返すので積まない）
def arr_cons_break_push(a, k)
  r = []
  a.each_cons(k) do |w|
    x = w.each { |y| break y * 2 if y < 0; r << y }
    r << x if x.is_a?(Integer)
  end
  r
end

# lo..hi の長さ k の窓ごとに、同じことをする
def range_cons_break_push(lo, hi, k)
  r = []
  (lo..hi).each_cons(k) do |w|
    x = w.each { |y| break y * 2 if y < 0; r << y }
    r << x if x.is_a?(Integer)
  end
  r
end

p arr_cons_break_push([1, 2, -3, 4, 5, -6, 7], 3), arr_cons_break_push([1, 2, 3], 4)
p arr_cons_break_push([], 2), arr_cons_break_push([-1, 10, 20, -30, 40], 2)
p range_cons_break_push(-3, 3, 3), range_cons_break_push(1, 4, 2)
p range_cons_break_push(3, 2, 2), range_cons_break_push(-2, -1, 5)
