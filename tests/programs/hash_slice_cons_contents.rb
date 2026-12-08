# spinel-refuses: Enumerator の with_index に続く reverse_each を Spinel が断る
# Hash から直接作った each_slice(k)・each_cons(k) の Enumerator の with_index(1) を reverse_each で回し、区切り・窓の中身の組を使う
# （docs/decisions/2026-12-08-hash-slice-cons-contents.md）。組は後ろの区切り・窓から順に [区切り, 位置] で来る。

# Hash の後ろの区切りから、区切りの最初の組の値を足し、位置 i が m を下回ったら IndexError で抜ける
def hash_slice_first_vals(h, k, m)
  t = 0
  begin
    h.each_slice(k).with_index(1).reverse_each do |s, i|
      raise IndexError if i < m
      t += s[0][1]
    end
  rescue IndexError
  end
  t
end

# Hash の後ろの窓から、窓の最初の組のキーを足し、位置 i が m を下回ったら break で抜ける
def hash_cons_first_keys(h, k, m)
  t = 0
  h.each_cons(k).with_index(1).reverse_each do |w, i|
    break if i < m
    t += w[0][0]
  end
  t
end

# Hash の後ろの窓から、窓の最初の組の値を配列に積み、位置 i が m を下回ったら break で抜ける（ブロックが配列を書き換える）
def hash_cons_vals_into(h, k, m)
  e = h.each_cons(k).with_index(1)
  r = []
  e.reverse_each do |w, i|
    break if i < m
    r << w[0][1]
  end
  r
end

p hash_slice_first_vals({ 1 => 2, 3 => 4, 5 => 6, 7 => 8, 9 => 10 }, 2, 2), hash_slice_first_vals({ 1 => 2, 3 => 4, 5 => 6 }, 2, 0)
p hash_slice_first_vals({}, 3, 1), hash_slice_first_vals({ 1 => 1, 2 => 20, 3 => 300, 4 => 4000 }, 3, 3)
p hash_cons_first_keys({ 1 => 2, 3 => 4, 5 => 6, 7 => 8, 9 => 10 }, 2, 2), hash_cons_first_keys({ 1 => 2, 3 => 4, 5 => 6 }, 2, 0)
p hash_cons_first_keys({ 1 => 2 }, 2, 1), hash_cons_first_keys({ 10 => 1, 20 => 2, 30 => 3, 40 => 4 }, 1, 2)
p hash_cons_vals_into({ 1 => 2, 3 => 4, 5 => 6, 7 => 8, 9 => 10 }, 2, 2), hash_cons_vals_into({ 1 => 2 }, 2, 1)
p hash_cons_vals_into({ 1 => 10, 2 => 20, 3 => 30 }, 1, 0)
