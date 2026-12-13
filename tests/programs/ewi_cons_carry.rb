# spinel-refuses: 固定した版の Spinel は配列・Range の each_with_index の Enumerator に each_cons を重ねた呼び出しを受けつけない
# 配列・Range の each_with_index の Enumerator に each_cons を重ねた Enumerator で、ブロックが窓の2番目の [値, 番号] の配列を書き換える
# （docs/decisions/2026-12-13-enumr-cons-carry.md）。2番目の値は次の窓の先頭に入るので、書き換えは次の窓に持ち越される

# 窓の2番目の値に先頭の値を足していき（前からの和）、それが t より大きい窓を数える（count）
def arr_ewi_cons_carry_count(xs, k, t)
  xs.each_with_index.each_cons(k).count { |s| s[1][0] = s[0][0] + s[1][0]; s[1][0] > t }
end

# Range で、前からの和が t より大きくなる最初の窓の位置（find_index）
def range_ewi_cons_carry_index(lo, up, k, t)
  (lo..up).each_with_index.each_cons(k).find_index { |s| s[1][0] = s[0][0] + s[1][0]; s[1][0] > t }
end

# 前からの和が t より大きくなる窓があるか（any?）。先に2番目の元の値が負の窓に出会ったら break で nil を返す
def arr_ewi_cons_carry_any(xs, k, t)
  xs.each_with_index.each_cons(k).any? { |s| break nil if s[1][0] < 0; s[1][0] = s[0][0] + s[1][0]; s[1][0] > t }
end

xs = [3, 1, 4, 1, 5]
ys = [2, 7, -1, 8]
p arr_ewi_cons_carry_count(xs, 2, 5)
p arr_ewi_cons_carry_count(xs, 3, 7)
p range_ewi_cons_carry_index(1, 6, 2, 9)
p range_ewi_cons_carry_index(1, 4, 3, 99)
p arr_ewi_cons_carry_any(xs, 2, 12)
p arr_ewi_cons_carry_any(ys, 2, 20)
p arr_ewi_cons_carry_any(ys, 3, 8)
p xs
