# spinel-refuses: Enumerator の with_index に続く reverse_each を Spinel が断る
# Hash から直接作った each_slice(k)・each_cons(k) の Enumerator の with_index(1) を reverse_each で回す
# （docs/decisions/2026-12-08-hash-slice-cons-wi-rev.md）。組は後ろの区切り・窓から順に [区切り, 位置] で来て、
# 区切り・窓の要素は Hash の組の配列 [k, v]。

# Hash の後ろの区切りから要素の数を足し、位置 i が m を下回ったら IndexError で抜ける
def hash_slice_wi_rev(h, k, m)
  t = 0
  begin
    h.each_slice(k).with_index(1).reverse_each do |s, i|
      raise IndexError if i < m
      t += s.length
    end
  rescue IndexError
  end
  t
end

# Hash の後ろの窓から要素の数を足し、位置 i が m を下回ったら break で抜ける
def hash_cons_wi_rev(h, k, m)
  t = 0
  h.each_cons(k).with_index(1).reverse_each do |w, i|
    break if i < m
    t += w.length
  end
  t
end

p hash_slice_wi_rev({ 1 => 2, 3 => 4, 5 => 6, 7 => 8, 9 => 10 }, 2, 2), hash_slice_wi_rev({ 1 => 2, 3 => 4, 5 => 6 }, 2, 0)
p hash_slice_wi_rev({}, 3, 1), hash_slice_wi_rev({ 1 => 1, 2 => 2, 3 => 3, 4 => 4 }, 3, 3)
p hash_cons_wi_rev({ 1 => 2, 3 => 4, 5 => 6, 7 => 8, 9 => 10 }, 2, 2), hash_cons_wi_rev({ 1 => 2, 3 => 4, 5 => 6 }, 2, 0)
p hash_cons_wi_rev({ 1 => 2 }, 2, 1), hash_cons_wi_rev({ 1 => 1, 2 => 2, 3 => 3, 4 => 4 }, 1, 5)
