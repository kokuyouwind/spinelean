# spinel-refuses: Enumerator の with_index に続く reverse_each を Spinel が断る
# 配列から直接作った each_slice(k) の Enumerator の with_index(1) を reverse_each で回す
# （docs/decisions/2026-12-08-arr-slice-enumr.md）。組は後ろの区切りから順に [区切り, 位置] で来る。

# 配列の後ろの区切りから長さを足し、位置 i が m を下回ったら IndexError で抜ける
def arr_slice_wi_rev(xs, k, m)
  t = 0
  begin
    xs.each_slice(k).with_index(1).reverse_each { |s, i| raise IndexError if i < m; t += s.length }
  rescue IndexError
  end
  t
end

p arr_slice_wi_rev([3, 1, 4, 1, 5, 9, 2], 2, 3), arr_slice_wi_rev([3, 1, 4, 1, 5, 9, 2], 3, 0), arr_slice_wi_rev([], 2, 1)
p arr_slice_wi_rev([2, 7, 1, 8, 2], 2, 9), arr_slice_wi_rev([2, 7, 1, 8, 2, 8], 2, 2)
