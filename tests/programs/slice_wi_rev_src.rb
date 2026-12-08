# spinel-refuses: Enumerator の with_index に続く reverse_each を Spinel が断る
# 配列の each・Range の each の Enumerator の each_slice(k)・each_cons(k) の with_index(1) を reverse_each で回す
# （docs/decisions/2026-12-08-slice-wi-rev-src.md）。組は後ろの区切り・窓から順に [区切り, 位置] で来る。

# 配列の後ろの区切りから長さを足し、位置 i が m を下回ったら IndexError で抜ける
def arr_slice_wi_rev(xs, k, m)
  t = 0
  begin
    xs.each.each_slice(k).with_index(1).reverse_each { |s, i| raise IndexError if i < m; t += s.length }
  rescue IndexError
  end
  t
end

# lo..up の後ろの窓から長さを足し、位置 i が m を下回ったら break で抜ける
def range_cons_wi_rev(lo, up, k, m)
  t = 0
  (lo..up).each.each_cons(k).with_index(1).reverse_each do |w, i|
    break if i < m
    t += w.length
  end
  t
end

p arr_slice_wi_rev([3, 1, 4, 1, 5, 9, 2], 2, 3), arr_slice_wi_rev([3, 1, 4, 1, 5, 9, 2], 3, 0), arr_slice_wi_rev([], 2, 1)
p arr_slice_wi_rev([2, 7, 1, 8, 2], 2, 9), arr_slice_wi_rev([2, 7, 1, 8, 2, 8], 2, 2)
p range_cons_wi_rev(1, 7, 3, 3), range_cons_wi_rev(-3, 3, 3, 0), range_cons_wi_rev(4, 5, 3, 1)
p range_cons_wi_rev(5, 1, 2, 1), range_cons_wi_rev(0, 4, 1, 5)
