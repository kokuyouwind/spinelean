# spinel-refuses: 固定した版の Spinel は配列・Range の each_with_index の Enumerator に each_cons を重ねた呼び出しを受けつけない
# 配列・Range の each_with_index の Enumerator に each_cons と each_with_object(memo) を重ねた Enumerator で、ブロック（|s, w|）が
# 窓の2番目の [値, 番号] の配列を書き換えて次の窓に持ち越しながら、memo も書き換える（docs/decisions/2026-12-14-ewi-cons-ewo-carry.md）。
# memo は呼び出しより前に作った配列で、どの窓も同じ memo といっしょに渡る

# 窓の2番目の値に前からの和を書き込み、それを memo に集める。最後に t より大きい窓の数（count）を足して memo を返す
def arr_ewi_cons_ewo_carry_collect(xs, k, t)
  m = []
  c = xs.each_with_index.each_cons(k).each_with_object(m).count { |s, w| s[1][0] = s[0][0] + s[1][0]; w << s[1][0]; s[1][0] > t }
  m << c
  m
end

# Range で、memo の先頭に前からの和を足していき（和の和）、それが t より大きくなる最初の窓の位置（find_index）
def range_ewi_cons_ewo_carry_acc_index(lo, up, k, t)
  (lo..up).each_with_index.each_cons(k).each_with_object([0]).find_index { |s, w| s[1][0] = s[0][0] + s[1][0]; w[0] = w[0] + s[1][0]; w[0] > t }
end

# 前からの和を memo に集めながら、t より大きい窓があるか（any?）。負の窓に先に出会ったら break で nil。最後に結果を足して memo を返す
def arr_ewi_cons_ewo_carry_any_collect(xs, k, t)
  m = []
  r = xs.each_with_index.each_cons(k).each_with_object(m).any? { |s, w| s[1][0] = s[0][0] + s[1][0]; w << s[1][0]; break nil if s[1][0] < 0; s[1][0] > t }
  m << r
  m
end

xs = [3, 1, 4, 1, 5]
ys = [2, -5, 9, 1]
p arr_ewi_cons_ewo_carry_collect(xs, 2, 5)
p arr_ewi_cons_ewo_carry_collect(xs, 3, 7)
p range_ewi_cons_ewo_carry_acc_index(1, 6, 2, 20)
p range_ewi_cons_ewo_carry_acc_index(1, 4, 3, 99)
p arr_ewi_cons_ewo_carry_any_collect(xs, 2, 6)
p arr_ewi_cons_ewo_carry_any_collect(xs, 2, 99)
p arr_ewi_cons_ewo_carry_any_collect(ys, 2, 20)
p xs
