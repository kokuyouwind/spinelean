# spinel-refuses: 固定した版の Spinel は Hash の each_with_index の Enumerator に each_cons を重ねた呼び出しを受けつけない
# Hash の each_with_index の Enumerator に each_cons を重ねた Enumerator で、ブロックが窓の2番目の値の組の配列を書き換えて次の窓に持ち越しながら、
# ブロックの外の配列 m も書き換える（docs/decisions/2026-12-14-hash-ewi-cons-carry-memo.md）。m は呼び出しより前に作った配列

# 窓の2番目の組の値に前からの和を書き込み、それを m に集める。最後に t より大きい窓の数（count）を足して m を返す
def hash_ewi_cons_carry_collect(h, k, t)
  m = []
  c = h.each_with_index.each_cons(k).count { |s| s[1][0][1] = s[0][0][1] + s[1][0][1]; m << s[1][0][1]; s[1][0][1] > t }
  m << c
  m
end

# m の先頭に前からの和を足していき（和の和）、それが t より大きくなる最初の窓の位置（find_index）
def hash_ewi_cons_carry_acc_index(h, k, t)
  m = [0]
  h.each_with_index.each_cons(k).find_index { |s| s[1][0][1] = s[0][0][1] + s[1][0][1]; m[0] = m[0] + s[1][0][1]; m[0] > t }
end

# 前からの和を m に集めながら、t より大きい窓があるか（any?）。負の窓に先に出会ったら break で nil。最後に結果を足して m を返す
def hash_ewi_cons_carry_any_collect(h, k, t)
  m = []
  r = h.each_with_index.each_cons(k).any? { |s| s[1][0][1] = s[0][0][1] + s[1][0][1]; m << s[1][0][1]; break nil if s[1][0][1] < 0; s[1][0][1] > t }
  m << r
  m
end

h = { 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }
g = { 10 => 2, 20 => -5, 30 => 9, 40 => 1 }
p hash_ewi_cons_carry_collect(h, 2, 5)
p hash_ewi_cons_carry_collect(h, 3, 7)
p hash_ewi_cons_carry_acc_index(h, 2, 20)
p hash_ewi_cons_carry_acc_index(g, 3, 99)
p hash_ewi_cons_carry_any_collect(h, 2, 6)
p hash_ewi_cons_carry_any_collect(h, 2, 99)
p hash_ewi_cons_carry_any_collect(g, 2, 20)
p h
