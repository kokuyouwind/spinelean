# Hash の each_slice・each_cons の Enumerator に重ねた each_with_object の Enumerator で、memo を書き換えてから break で抜ける
# （docs/decisions/2026-12-12-hash-slice-cons-ewo.md）。arr_range_slice_cons_ewo_memo.rb の形を Hash に広げる

# Hash を k 組ずつに区切り、区切りの最初の組の値を memo に足していく。その値が t より大きい区切りを足したら止まる（any? が true）。
# 先に最初の組の値が負の区切りに出会ったら足さずに break で nil を返す。最後に足した数を返す
def hash_slice_collect_until(h, k, t)
  m = []
  h.each_slice(k).each_with_object(m).any? { |s, w| break nil if s[0][1] < 0; w << s[0][1]; s[0][1] > t }
  m.size
end

# 2組ずつの窓の最初の組の値を memo に足してから memo の先頭（最初の値）と比べ、窓の2つ目の組の値がそれより大きい窓を数える。
# 先に最初の組の値が負の窓に出会ったら break で -1 を返す
def hash_cons_count_over_first(h)
  m = []
  h.each_cons(2).each_with_object(m).count { |s, w| break -1 if s[0][1] < 0; w << s[0][1]; s[1][1] > w[0] }
end

# Hash を k 組ずつに区切り、区切りの最初の組の値を memo に足していき、その値が u の区切りを足したら止まる（find_index）。
# 先にその値が t より大きい区切りに出会ったら足さずに break で nil を返す。最後に足した数を返す
def hash_slice_collect_index(h, k, u, t)
  m = []
  h.each_slice(k).each_with_object(m).find_index { |s, w| break nil if s[0][1] > t; w << s[0][1]; s[0][1] == u }
  m.size
end

# 2組ずつの窓の2つ目の組の値を memo に足していき、その値が t より大きい窓を足したら止まって組 [窓, memo] を返す（find）。
# 先に最初の組の値が負の窓に出会ったら break で nil を返す
def hash_cons_find(h, t)
  m = []
  h.each_cons(2).each_with_object(m).find { |s, w| break nil if s[0][1] < 0; w << s[1][1]; s[1][1] > t }
end

h = { 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }
g = { 1 => 3, 2 => 9, 3 => -1, 4 => 7 }
p hash_slice_collect_until(h, 2, 9)
p hash_slice_collect_until(h, 2, 3)
p hash_slice_collect_until(g, 2, 99)
p hash_slice_collect_until({}, 2, 0)
p hash_cons_count_over_first(h)
p hash_cons_count_over_first(g)
p hash_slice_collect_index(h, 2, 4, 9)
p hash_slice_collect_index(h, 2, 4, 3)
p hash_cons_find(h, 3)
p hash_cons_find(h, 9)
p hash_cons_find(g, 99)
