# spinel-refuses: 固定した版の Spinel は Hash の each_with_index の Enumerator に each_cons を重ねた呼び出しを受けつけない
# Hash の each_with_index の Enumerator に each_cons を重ねた Enumerator で、ブロックが窓の2番目の値の組の配列（[キー, 値]）を書き換える
# （docs/decisions/2026-12-13-hash-cons-pair-carry.md）。2番目の値は次の窓の先頭に入るので、書き換えは次の窓に持ち越される。
# 組の配列は回すたびに Hash から作った配列なので、Hash は元のまま

# 窓の2番目の組の値に先頭の組の値を足していき（前からの和）、それが t より大きい窓を数える（count）
def hash_ewi_cons_carry_count(h, k, t)
  h.each_with_index.each_cons(k).count { |s| s[1][0][1] = s[0][0][1] + s[1][0][1]; s[1][0][1] > t }
end

# 前からの和が t より大きくなる最初の窓の位置（find_index）
def hash_ewi_cons_carry_index(h, k, t)
  h.each_with_index.each_cons(k).find_index { |s| s[1][0][1] = s[0][0][1] + s[1][0][1]; s[1][0][1] > t }
end

# 前からの和が t より大きくなる窓があるか（any?）。先に前からの和が負になる窓に出会ったら break で nil を返す
def hash_ewi_cons_carry_any(h, k, t)
  h.each_with_index.each_cons(k).any? { |s| s[1][0][1] = s[0][0][1] + s[1][0][1]; break nil if s[1][0][1] < 0; s[1][0][1] > t }
end

h = { 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }
g = { 10 => 2, 20 => -5, 30 => 9, 40 => 1 }
p hash_ewi_cons_carry_count(h, 2, 5)
p hash_ewi_cons_carry_count(h, 3, 7)
p hash_ewi_cons_carry_index(h, 2, 8)
p hash_ewi_cons_carry_index(g, 3, 99)
p hash_ewi_cons_carry_any(h, 2, 12)
p hash_ewi_cons_carry_any(h, 2, 99)
p hash_ewi_cons_carry_any(g, 2, 20)
p h
