# spinel-refuses: 固定した版の Spinel は配列・Range の each_with_index の Enumerator に each_cons を重ねた呼び出しを受けつけない
# 配列・Range の each_with_index の Enumerator に each_cons と with_index(o) を重ねた Enumerator で、ブロック（|s, j|）が
# 窓の2番目の [値, 番号] の配列を書き換えて次の窓に持ち越しながら、with_index の番号 j を読む（docs/decisions/2026-12-14-ewi-cons-wi-carry.md）。
# j は窓の位置に o を足したもの

# 窓の2番目の値に先頭の値を足していき（前からの和）、それが with_index の番号より大きい窓を数える（count）
def arr_ewi_cons_wi_carry_count(xs, k, o)
  xs.each_with_index.each_cons(k).with_index(o).count { |s, j| s[1][0] = s[0][0] + s[1][0]; s[1][0] > j }
end

# Range で、前からの和から with_index の番号を引いた値が t より大きくなる最初の窓の位置（find_index）
def range_ewi_cons_wi_carry_index(lo, up, k, o, t)
  (lo..up).each_with_index.each_cons(k).with_index(o).find_index { |s, j| s[1][0] = s[0][0] + s[1][0]; s[1][0] - j > t }
end

# 前からの和が t と with_index の番号の和より大きい窓があるか（any?）。先に前からの和が負になる窓に出会ったら break で nil を返す
def arr_ewi_cons_wi_carry_any(xs, k, o, t)
  xs.each_with_index.each_cons(k).with_index(o).any? { |s, j| s[1][0] = s[0][0] + s[1][0]; break nil if s[1][0] < 0; s[1][0] > t + j }
end

xs = [3, 1, 4, 1, 5]
ys = [2, -5, 9, 1]
p arr_ewi_cons_wi_carry_count(xs, 2, 0)
p arr_ewi_cons_wi_carry_count(xs, 3, 5)
p range_ewi_cons_wi_carry_index(1, 6, 2, 10, 0)
p range_ewi_cons_wi_carry_index(1, 4, 3, 0, 99)
p arr_ewi_cons_wi_carry_any(xs, 2, 1, 6)
p arr_ewi_cons_wi_carry_any(xs, 2, 1, 99)
p arr_ewi_cons_wi_carry_any(ys, 2, 0, 20)
p xs
