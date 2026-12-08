# spinel-refuses: Enumerator の with_index に続く reverse_each を Spinel が断る
# 配列から直接作った each_cons(k) の Enumerator の with_index(1) を reverse_each で回す
# （docs/decisions/2026-12-08-arr-cons-enumr.md）。組は後ろの窓から順に [窓, 位置] で来る。

# 配列の後ろの窓から長さを足し、位置 i が m を下回ったら break で抜ける
def arr_cons_wi_rev(xs, k, m)
  t = 0
  xs.each_cons(k).with_index(1).reverse_each do |w, i|
    break if i < m
    t += w.length
  end
  t
end

p arr_cons_wi_rev([3, 1, 4, 1, 5, 9, 2], 3, 3), arr_cons_wi_rev([3, 1, 4, 1, 5, 9, 2], 3, 0), arr_cons_wi_rev([], 2, 1)
p arr_cons_wi_rev([2, 7], 3, 1), arr_cons_wi_rev([2, 7, 1, 8, 2], 1, 5)
