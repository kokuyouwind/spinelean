# Hash の each_with_object の Enumerator に each_slice を重ねた Enumerator で、ブロックが渡された区切りの配列や、その中の組の配列を
# 書き換えてから読む（docs/decisions/2026-12-13-enumr-slice-mutate.md）。区切りも組の配列も回すたびに作る新しい配列なので、
# 書き換えは次の区切りにも Hash にも届かない

# 区切りの先頭を区切りの最後の [組, memo] に置き換え、その組の値が t より大きい区切りがあるか（any?）。
# 先に最初の組の値が負の区切りに出会ったら break で nil を返す
def hash_ewo_slice_last_any(h, k, t)
  h.each_with_object([]).each_slice(k).any? { |s| break nil if s[0][0][1] < 0; s[0] = s.last; s[0][0][1] > t }
end

# 区切りの最初の組の配列の値を2倍に書き換え、それが t より大きい区切りを数える（count）。Hash の値は変わらない
def hash_ewo_slice_double_count(h, k, t)
  h.each_with_object([]).each_slice(k).count { |s| s[0][0][1] = s[0][0][1] * 2; s[0][0][1] > t }
end

# 区切りの最初の組の配列のキーを値で書き換え、それが u の区切りの位置を返す（find_index）。
# 先に最初の組の値が t より大きい区切りに出会ったら break で nil を返す
def hash_ewo_slice_key_index(h, k, u, t)
  h.each_with_object([]).each_slice(k).find_index { |s| break nil if s[0][0][1] > t; s[0][0][0] = s[0][0][1]; s[0][0][0] == u }
end

# 区切りの最後に区切りの先頭をもう1つ足し、最初の組の値が t より大きい区切りを返す（find）。返す区切りは足したあとのもの。
# 先に最初の組の値が負の区切りに出会ったら break で nil を返す
def hash_ewo_slice_dup_find(h, k, t)
  h.each_with_object([]).each_slice(k).find { |s| break nil if s[0][0][1] < 0; s << s[0]; s[0][0][1] > t }
end

h = { 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }
g = { 1 => 3, 2 => 9, 3 => -1, 4 => 7 }
p hash_ewo_slice_last_any(h, 2, 4)
p hash_ewo_slice_last_any(h, 2, 5)
p hash_ewo_slice_last_any(g, 2, 99)
p hash_ewo_slice_double_count(h, 2, 5)
p hash_ewo_slice_double_count(g, 3, 5)
p hash_ewo_slice_key_index(h, 2, 4, 9)
p hash_ewo_slice_key_index(h, 2, 4, 3)
p hash_ewo_slice_dup_find(h, 2, 3)
p hash_ewo_slice_dup_find(g, 2, 99)
p h
