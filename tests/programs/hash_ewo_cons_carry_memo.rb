# Hash の each_with_object の Enumerator に each_cons を重ねた Enumerator で、ブロックが窓の2番目の値の組の配列を書き換えて次の窓に持ち越しながら、
# memo も書き換える（docs/decisions/2026-12-13-hash-ewo-cons-carry-memo.md）。memo は呼び出しより前に作った配列で、どの値も同じ memo を持つ

# 窓の2番目の組の値に前からの和を書き込み、それを memo に集める。最後に t より大きい窓の数（count）を足して memo を返す
def hash_ewo_cons_carry_collect(h, k, t)
  m = []
  c = h.each_with_object(m).each_cons(k).count { |s| s[1][0][1] = s[0][0][1] + s[1][0][1]; s[0][1] << s[1][0][1]; s[1][0][1] > t }
  m << c
  m
end

# memo の先頭に前からの和を足していき（和の和）、それが t より大きくなる最初の窓の位置（find_index）
def hash_ewo_cons_carry_acc_index(h, k, t)
  h.each_with_object([0]).each_cons(k).find_index { |s| s[1][0][1] = s[0][0][1] + s[1][0][1]; s[0][1][0] = s[0][1][0] + s[1][0][1]; s[0][1][0] > t }
end

# 前からの和を memo に集めながら、t より大きい窓があるか（any?）。負の窓に先に出会ったら break で nil。最後に結果を足して memo を返す
def hash_ewo_cons_carry_any_collect(h, k, t)
  m = []
  r = h.each_with_object(m).each_cons(k).any? { |s| s[1][0][1] = s[0][0][1] + s[1][0][1]; s[0][1] << s[1][0][1]; break nil if s[1][0][1] < 0; s[1][0][1] > t }
  m << r
  m
end

h = { 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }
g = { 10 => 2, 20 => -5, 30 => 9, 40 => 1 }
p hash_ewo_cons_carry_collect(h, 2, 5)
p hash_ewo_cons_carry_collect(h, 3, 7)
p hash_ewo_cons_carry_acc_index(h, 2, 20)
p hash_ewo_cons_carry_acc_index(g, 3, 99)
p hash_ewo_cons_carry_any_collect(h, 2, 6)
p hash_ewo_cons_carry_any_collect(h, 2, 99)
p hash_ewo_cons_carry_any_collect(g, 2, 20)
p h
