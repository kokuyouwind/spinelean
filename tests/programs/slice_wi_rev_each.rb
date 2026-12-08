# spinel-refuses: Enumerator の with_index に続く reverse_each を Spinel が断る
# n.times の each_slice(k)・each_cons(k) の Enumerator の with_index(1) を reverse_each で回す
# （docs/decisions/2026-12-08-slice-wi-rev-each.md）。組は後ろの区切り・窓から順に [区切り, 位置] で来る。

# 後ろの区切りから長さを足し、位置 i が m を下回ったら IndexError で抜ける
def slice_wi_rev(n, k, m)
  t = 0
  begin
    n.times.each_slice(k).with_index(1).reverse_each { |s, i| raise IndexError if i < m; t += s.length }
  rescue IndexError
  end
  t
end

# 後ろの窓から長さを足し、位置 i が m を下回ったら break で抜ける
def cons_wi_rev(n, k, m)
  t = 0
  n.times.each_cons(k).with_index(1).reverse_each do |w, i|
    break if i < m
    t += w.length
  end
  t
end

p slice_wi_rev(7, 2, 3), slice_wi_rev(7, 3, 0), slice_wi_rev(0, 2, 1), slice_wi_rev(5, 2, 9), slice_wi_rev(6, 2, 2)
p cons_wi_rev(7, 3, 3), cons_wi_rev(7, 3, 0), cons_wi_rev(2, 3, 1), cons_wi_rev(5, 2, 9), cons_wi_rev(5, 1, 5)
