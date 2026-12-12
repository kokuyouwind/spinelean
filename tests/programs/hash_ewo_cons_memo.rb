# Hash の each_with_object の Enumerator に each_cons を重ねた Enumerator で、窓の中の memo を書き換えてから break で抜ける
# （docs/decisions/2026-12-12-enumr-cons-fresh.md）。hash_ewo_slice_memo.rb の each_cons 版（窓の値は [組, memo]）

# Hash の [組, memo] の長さ k の窓を順に見て、窓の最初の組の値を memo に足していく。その値が t より大きい窓を足したら止まる（any? が true）。
# 先に最初の組の値が負の窓に出会ったら足さずに break で nil を返す。最後に足した数を返す
def hash_ewo_cons_collect_until(h, k, t)
  m = []
  h.each_with_object(m).each_cons(k).any? { |s| break nil if s[0][0][1] < 0; s[0][1] << s[0][0][1]; s[0][0][1] > t }
  m.size
end

# 窓の最初の組の値を memo に足してから memo の先頭（最初の値）と比べ、それより大きい窓を数える。
# 先に最初の組の値が負の窓に出会ったら break で -1 を返す
def hash_ewo_cons_count_over_first(h, k)
  m = []
  h.each_with_object(m).each_cons(k).count { |s| break -1 if s[0][0][1] < 0; s[0][1] << s[0][0][1]; s[0][0][1] > s[0][1][0] }
end

# 窓の最初の組の値を memo に足していき、その値が u の窓を足したら止まる（find_index）。
# 先にその値が t より大きい窓に出会ったら足さずに break で nil を返す。最後に足した数を返す
def hash_ewo_cons_collect_index(h, k, u, t)
  m = []
  h.each_with_object(m).each_cons(k).find_index { |s| break nil if s[0][0][1] > t; s[0][1] << s[0][0][1]; s[0][0][1] == u }
  m.size
end

# 窓の最初の組の値を memo に足していき、その値が t より大きい窓を足したら止まってその窓を返す（find）。
# 先に最初の組の値が負の窓に出会ったら break で nil を返す
def hash_ewo_cons_find(h, k, t)
  m = []
  h.each_with_object(m).each_cons(k).find { |s| break nil if s[0][0][1] < 0; s[0][1] << s[0][0][1]; s[0][0][1] > t }
end

h = { 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }
g = { 1 => 3, 2 => 9, 3 => -1, 4 => 7 }
p hash_ewo_cons_collect_until(h, 2, 9)
p hash_ewo_cons_collect_until(g, 2, 99)
p hash_ewo_cons_count_over_first(h, 2)
p hash_ewo_cons_count_over_first(g, 2)
p hash_ewo_cons_collect_index(h, 3, 4, 9)
p hash_ewo_cons_find(h, 2, 3)
p hash_ewo_cons_find(g, 2, 99)
