# each_slice・each_cons の Enumerator に重ねた each_with_object の Enumerator で、memo を書き換えてから break で抜ける
# （docs/decisions/2026-12-12-enumr-ewo-memo.md）。arr_range_ewo_memo.rb の形を、区切り・窓を渡す Enumerator に広げる

# 配列を k 個ずつに区切り、区切りの先頭を memo に足していく。先頭が t より大きい区切りを足したら止まる（any? が true）。
# 先に先頭が負の区切りに出会ったら足さずに break で nil を返す。最後に足した数を返す
def slice_collect_until(xs, k, t)
  m = []
  xs.each_slice(k).each_with_object(m).any? { |s, w| break nil if s[0] < 0; w << s[0]; s[0] > t }
  m.size
end

# 2つずつの窓の先頭を memo に足してから memo の先頭（最初の窓の先頭）と比べ、窓の2つ目がそれより大きい窓を数える。
# 先に先頭が負の窓に出会ったら break で -1 を返す
def cons_count_over_first(xs)
  m = []
  xs.each_cons(2).each_with_object(m).count { |s, w| break -1 if s[0] < 0; w << s[0]; s[1] > w[0] }
end

# Range を k 個ずつに区切り、区切りの先頭を memo に足していき、先頭が u の区切りを足したら止まる（find_index）。
# 先に先頭が t より大きい区切りに出会ったら足さずに break で nil を返す。最後に足した数を返す
def range_slice_collect_index(lo, up, k, u, t)
  m = []
  (lo..up).each_slice(k).each_with_object(m).find_index { |s, w| break nil if s[0] > t; w << s[0]; s[0] == u }
  m.size
end

# Range の2つずつの窓の2つ目を memo に足していき、2つ目が t より大きい窓を足したら止まって組 [窓, memo] を返す（find）。
# 先に先頭が負の窓に出会ったら break で nil を返す
def range_cons_find(lo, up, t)
  m = []
  (lo..up).each_cons(2).each_with_object(m).find { |s, w| break nil if s[0] < 0; w << s[1]; s[1] > t }
end

p slice_collect_until([1, 2, 3, 4, 5], 2, 9)
p slice_collect_until([1, 2, 3, 4, 5], 2, 2)
p slice_collect_until([1, 2, -3, 4, 5], 2, 9)
p slice_collect_until([], 2, 0)
p cons_count_over_first([3, 1, 4, 1, 5])
p cons_count_over_first([3, 9, -1, 7])
p cons_count_over_first([3])
p range_slice_collect_index(1, 9, 2, 5, 9)
p range_slice_collect_index(1, 9, 2, 5, 2)
p range_slice_collect_index(1, 3, 2, 7, 9)
p range_cons_find(1, 5, 9)
p range_cons_find(1, 5, 2)
p range_cons_find(-1, 5, 2)
p range_cons_find(5, 1, 0)
