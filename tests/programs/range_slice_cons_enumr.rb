# spinel-refuses: Enumerator の with_index に続く reverse_each を Spinel が断る
# Range から直接作った each_slice(k)・each_cons(k) の Enumerator の with_index(1) を reverse_each で回す
# （docs/decisions/2026-12-08-range-slice-cons-enumr.md）。組は後ろの区切り・窓から順に [区切り, 位置] で来る。

# Range の後ろの区切りから長さを足し、位置 i が m を下回ったら IndexError で抜ける
def range_slice_wi_rev(lo, up, k, m)
  t = 0
  begin
    (lo..up).each_slice(k).with_index(1).reverse_each do |s, i|
      raise IndexError if i < m
      t += s.length
    end
  rescue IndexError
  end
  t
end

# Range の後ろの窓から長さを足し、位置 i が m を下回ったら break で抜ける
def range_cons_wi_rev(lo, up, k, m)
  t = 0
  (lo..up).each_cons(k).with_index(1).reverse_each do |w, i|
    break if i < m
    t += w.length
  end
  t
end

p range_slice_wi_rev(1, 7, 3, 2), range_slice_wi_rev(1, 7, 3, 0), range_slice_wi_rev(5, 4, 2, 1)
p range_slice_wi_rev(-3, 6, 4, 3), range_slice_wi_rev(0, 5, 2, 9)
p range_cons_wi_rev(1, 7, 3, 3), range_cons_wi_rev(1, 7, 3, 0), range_cons_wi_rev(5, 4, 2, 1)
p range_cons_wi_rev(2, 3, 3, 1), range_cons_wi_rev(-2, 2, 1, 5)
