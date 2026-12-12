# spinel-refuses: 固定した版の Spinel は配列・Range の each_with_index の Enumerator に each_slice・each_cons を重ねた呼び出しを受けつけない
# 配列・Range の each_with_index の Enumerator に each_slice・each_cons を重ねた Enumerator で、区切り・窓の中の値と番号を読み、break で抜ける
# （docs/decisions/2026-12-13-arr-ewi-slice-cons.md）。窓の後ろの値（s[1]）も読む

# 配列の [値, 番号] を k 個ずつに区切り、区切りの最初の値がその番号より大きい区切りがあるか（any?）。
# 先に最初の値が t より小さい区切りに出会ったら break で nil を返す
def arr_ewi_slice_any(xs, k, t)
  xs.each_with_index.each_slice(k).any? { |s| break nil if s[0][0] < t; s[0][0] > s[0][1] }
end

# 区切りの最初の値が t より大きい区切りを返す（find）。先に最初の値が負の区切りに出会ったら break で nil を返す
def arr_ewi_slice_find(xs, k, t)
  xs.each_with_index.each_slice(k).find { |s| break nil if s[0][0] < 0; s[0][0] > t }
end

# 長さ k の窓の2番目の値が最初の値より大きい窓を数える（count）。先に2番目の値が負の窓に出会ったら break で -1 を返す
def arr_ewi_cons_count_up(xs, k)
  xs.each_with_index.each_cons(k).count { |s| break -1 if s[1][0] < 0; s[0][0] < s[1][0] }
end

# Range の長さ k の窓で、2番目の値が u の窓の位置を返す（find_index）。
# 先に2番目の番号が t より大きい窓に出会ったら break で nil を返す
def range_ewi_cons_index(lo, up, k, u, t)
  (lo..up).each_with_index.each_cons(k).find_index { |s| break nil if s[1][1] > t; s[1][0] == u }
end

p arr_ewi_slice_any([3, 1, 4, 1, 5], 2, 0)
p arr_ewi_slice_any([0, 5, 1, 5], 2, 0)
p arr_ewi_slice_any([0, 5, 1, 5], 2, 1)
p arr_ewi_slice_find([3, 1, 4, 1, 5], 2, 3)
p arr_ewi_slice_find([3, 9, -1, 7], 2, 99)
p arr_ewi_cons_count_up([3, 1, 4, 1, 5], 2)
p arr_ewi_cons_count_up([3, 9, -1, 7], 3)
p range_ewi_cons_index(5, 9, 2, 7, 9)
p range_ewi_cons_index(5, 9, 3, 8, 1)
