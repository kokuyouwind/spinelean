# spinel-refuses: 固定した版の Spinel は配列・Range の each_with_index の Enumerator に each_slice・each_cons を重ねた呼び出しを受けつけない
# 配列・Range の each_with_index の Enumerator に each_cons・each_slice を重ねた Enumerator で、ブロックが渡された窓・区切りの配列や、
# 区切りの中の [値, 番号] の配列を書き換えてから読む（docs/decisions/2026-12-13-arr-ewi-mutate.md）。窓・区切りの配列は回すたびに作る
# 写しで、区切りの中の [値, 番号] も回すたびに作る新しい配列なので、書き換えは次の窓・区切りにも元の配列にも届かない
# （窓の中の [値, 番号] の配列は次の窓と同じものなので、ここでは書き換えない）

# 窓の先頭を窓の最後の [値, 番号] に置き換え、その値が t より大きい窓があるか（any?）。
# 先に最初の値が負の窓に出会ったら break で nil を返す
def arr_ewi_cons_last_any(xs, k, t)
  xs.each_with_index.each_cons(k).any? { |s| break nil if s[0][0] < 0; s[0] = s.last; s[0][0] > t }
end

# Range の窓の最後に窓の先頭をもう1つ足し、足した最後の値が t より大きい窓を数える（count）
def range_ewi_cons_dup_count(lo, up, k, t)
  (lo..up).each_with_index.each_cons(k).count { |s| s << s[0]; s.last[0] > t }
end

# 区切りの最初の [値, 番号] の値を2倍に書き換え、それが t より大きい区切りを数える（count）。元の配列は変わらない
def arr_ewi_slice_double_count(xs, k, t)
  xs.each_with_index.each_slice(k).count { |s| s[0][0] = s[0][0] * 2; s[0][0] > t }
end

# Range の区切りの先頭を区切りの最後の [値, 番号] に置き換え、その値が u の区切りの位置を返す（find_index）。
# 先に最初の番号が t より大きい区切りに出会ったら break で nil を返す
def range_ewi_slice_last_index(lo, up, k, u, t)
  (lo..up).each_with_index.each_slice(k).find_index { |s| break nil if s[0][1] > t; s[0] = s.last; s[0][0] == u }
end

xs = [3, 1, 4, 1, 5]
ys = [3, 9, -1, 7]
p arr_ewi_cons_last_any(xs, 2, 4)
p arr_ewi_cons_last_any(xs, 3, 5)
p arr_ewi_cons_last_any(ys, 2, 99)
p range_ewi_cons_dup_count(1, 6, 2, 3)
p range_ewi_cons_dup_count(5, 9, 3, 6)
p arr_ewi_slice_double_count(xs, 2, 5)
p arr_ewi_slice_double_count(ys, 3, 0)
p range_ewi_slice_last_index(5, 11, 3, 10, 9)
p range_ewi_slice_last_index(5, 11, 3, 10, 2)
p xs
