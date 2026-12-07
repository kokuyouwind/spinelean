# 配列の each を reverse_each で2段・3段重ねた Enumerator を each_slice・each_cons で区切って回し、
# ブロックが例外で抜けて rescue に来る仕様（docs/decisions/2026-12-07-cons-ewi-array-deep.md）。

def arr_rev2_slice_raise(a, k, m)
  t = 0
  c = 0
  begin
    a.each.reverse_each.reverse_each.each_slice(k) { |s| raise IndexError if c >= m; t += s.length; c += 1 }
  rescue IndexError
  end
  t
end

def arr_rev3_cons_raise(a, m)
  t = 0
  c = 0
  begin
    a.each.reverse_each.reverse_each.reverse_each.each_cons(2) { |w| raise IndexError if c >= m; t += w[0] * w[1]; c += 1 }
  rescue IndexError
  end
  t
end

p arr_rev2_slice_raise([4, 5, 6, 7, 8], 2, 2), arr_rev2_slice_raise([4, 5, 6], 2, 10), arr_rev2_slice_raise([], 2, 1), arr_rev2_slice_raise([1, 2], 1, 0)
p arr_rev3_cons_raise([1, 2, 3, 4], 2), arr_rev3_cons_raise([1, 2, 3, 4], 10), arr_rev3_cons_raise([5], 1), arr_rev3_cons_raise([2, 3], 0)
