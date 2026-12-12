# Hash の each_with_object の Enumerator に each_cons を重ねた Enumerator で、ブロックが渡された窓の配列を書き換えてから読む
# （docs/decisions/2026-12-13-enumr-cons-mutate.md）。窓の配列は回すたびに作る写しなので、窓の配列の書き換えは次の窓にも
# Hash にも届かない（中の [組, memo] の配列は次の窓と同じものなので、ここでは書き換えない）

# 窓の先頭を窓の最後の [組, memo] に置き換え、その組の値が t より大きい窓があるか（any?）。
# 先に最初の組の値が負の窓に出会ったら break で nil を返す
def hash_ewo_cons_last_any(h, k, t)
  h.each_with_object([]).each_cons(k).any? { |s| break nil if s[0][0][1] < 0; s[0] = s.last; s[0][0][1] > t }
end

# 窓の最後に窓の先頭をもう1つ足し、足した最後の組の値が t より大きい窓を数える（count）
def hash_ewo_cons_dup_count(h, k, t)
  h.each_with_object([]).each_cons(k).count { |s| s << s[0]; s.last[0][1] > t }
end

# 窓の先頭を2番目の [組, memo] に置き換え、その組の値が u の窓の位置を返す（find_index）。
# 先に最初の組の値が t より大きい窓に出会ったら break で nil を返す
def hash_ewo_cons_second_index(h, k, u, t)
  h.each_with_object([]).each_cons(k).find_index { |s| break nil if s[0][0][1] > t; s[0] = s[1]; s[0][0][1] == u }
end

# 窓の最後に窓の先頭をもう1つ足し、最初の組の値が t より大きい窓を返す（find）。返す窓は足したあとのもの。
# 先に最初の組の値が負の窓に出会ったら break で nil を返す
def hash_ewo_cons_dup_find(h, k, t)
  h.each_with_object([]).each_cons(k).find { |s| break nil if s[0][0][1] < 0; s << s[0]; s[0][0][1] > t }
end

h = { 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }
g = { 1 => 3, 2 => 9, 3 => -1, 4 => 7 }
p hash_ewo_cons_last_any(h, 2, 4)
p hash_ewo_cons_last_any(h, 3, 5)
p hash_ewo_cons_last_any(g, 2, 99)
p hash_ewo_cons_dup_count(h, 2, 2)
p hash_ewo_cons_dup_count(g, 3, 5)
p hash_ewo_cons_second_index(h, 2, 4, 9)
p hash_ewo_cons_second_index(h, 2, 4, 2)
p hash_ewo_cons_dup_find(h, 2, 3)
p hash_ewo_cons_dup_find(g, 2, 99)
p h
