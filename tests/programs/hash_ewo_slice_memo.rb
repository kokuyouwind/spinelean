# Hash の each_with_object の Enumerator に each_slice を重ねた Enumerator で、区切りの中の memo を書き換えてから break で抜ける
# （docs/decisions/2026-12-12-enumr-slice-fresh.md）。hash_slice_cons_ewo_memo.rb の逆の順（区切りの値は [組, memo]）

# Hash の [組, memo] を k 個ずつに区切り、区切りの最初の組の値を memo に足していく。その値が t より大きい区切りを足したら止まる（any? が true）。
# 先に最初の組の値が負の区切りに出会ったら足さずに break で nil を返す。最後に足した数を返す
def hash_ewo_slice_collect_until(h, k, t)
  m = []
  h.each_with_object(m).each_slice(k).any? { |s| break nil if s[0][0][1] < 0; s[0][1] << s[0][0][1]; s[0][0][1] > t }
  m.size
end

# 区切りの最初の組の値を memo に足してから memo の先頭（最初の値）と比べ、それより大きい区切りを数える。
# 先に最初の組の値が負の区切りに出会ったら break で -1 を返す
def hash_ewo_slice_count_over_first(h, k)
  m = []
  h.each_with_object(m).each_slice(k).count { |s| break -1 if s[0][0][1] < 0; s[0][1] << s[0][0][1]; s[0][0][1] > s[0][1][0] }
end

# 区切りの最初の組の値を memo に足していき、その値が u の区切りを足したら止まる（find_index）。
# 先にその値が t より大きい区切りに出会ったら足さずに break で nil を返す。最後に足した数を返す
def hash_ewo_slice_collect_index(h, k, u, t)
  m = []
  h.each_with_object(m).each_slice(k).find_index { |s| break nil if s[0][0][1] > t; s[0][1] << s[0][0][1]; s[0][0][1] == u }
  m.size
end

# 区切りの最初の組の値を memo に足していき、その値が t より大きい区切りを足したら止まってその区切りを返す（find）。
# 先に最初の組の値が負の区切りに出会ったら break で nil を返す
def hash_ewo_slice_find(h, k, t)
  m = []
  h.each_with_object(m).each_slice(k).find { |s| break nil if s[0][0][1] < 0; s[0][1] << s[0][0][1]; s[0][0][1] > t }
end

h = { 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }
g = { 1 => 3, 2 => 9, 3 => -1, 4 => 7 }
p hash_ewo_slice_collect_until(h, 2, 9)
p hash_ewo_slice_collect_until(h, 2, 3)
p hash_ewo_slice_collect_until(g, 2, 99)
p hash_ewo_slice_count_over_first(h, 2)
p hash_ewo_slice_count_over_first(g, 2)
p hash_ewo_slice_collect_index(h, 2, 4, 9)
p hash_ewo_slice_collect_index(h, 2, 4, 3)
p hash_ewo_slice_find(h, 2, 3)
p hash_ewo_slice_find(h, 2, 4)
p hash_ewo_slice_find(g, 2, 99)
