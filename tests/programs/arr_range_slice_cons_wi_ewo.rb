# each_slice・each_cons の Enumerator に with_index・each_with_index を重ね、その上に each_with_object を重ねて、
# ブロックの分解の引数 |(s, i), w| で区切り・窓と番号と memo を受け取る（docs/decisions/2026-12-12-enumr-wi-ewo.md）。
# arr_range_slice_cons_ewo_wi.rb の with_index と each_with_object の順を逆にしたもの

# 配列を k 個ずつに区切り、区切りの先頭を memo に足していく。先頭が t + i（i は 1 から数える番号）より大きい区切りを足したら止まる
# （any? が true）。先に先頭が負の区切りに出会ったら足さずに break で nil を返す。最後に足した数を返す
def slice_wi_ewo_collect(xs, k, t)
  m = []
  xs.each_slice(k).with_index(1).each_with_object(m).any? { |(s, i), w| break nil if s[0] < 0; w << s[0]; s[0] > t + i }
  m.size
end

# 2つずつの窓の先頭を memo に足してから memo の i 番目（いま足した窓の先頭）と窓の2つ目を比べ、2つ目のほうが大きい窓を数える。
# 先に先頭が負の窓に出会ったら break で -1 を返す
def cons_ewi_ewo_count_up(xs)
  m = []
  xs.each_cons(2).each_with_index.each_with_object(m).count { |(s, i), w| break -1 if s[0] < 0; w << s[0]; s[1] > w[i] }
end

# Range を k 個ずつに区切り、番号（o から数える）を memo に足していき、先頭が u の区切りで止まる（find_index）。
# 先に先頭が t より大きい区切りに出会ったら足さずに break で nil を返す。最後に足した数を返す
def range_slice_wio_ewo_index(lo, up, k, o, u, t)
  m = []
  (lo..up).each_slice(k).with_index(o).each_with_object(m).find_index { |(s, i), w| break nil if s[0] > t; w << i; s[0] == u }
  m.size
end

# Range の2つずつの窓の2つ目を memo に足していき、2つ目が t より大きい窓を足したら止まって組 [[窓, 番号], memo] を返す（find）。
# 先に先頭が負の窓に出会ったら break で nil を返す
def range_cons_wi_ewo_find(lo, up, t)
  m = []
  (lo..up).each_cons(2).with_index(1).each_with_object(m).find { |(s, i), w| break nil if s[0] < 0; w << s[1]; s[1] > t }
end

p slice_wi_ewo_collect([1, 2, 3, 4, 5], 2, 0)
p slice_wi_ewo_collect([1, 2, 3, 4, 5], 2, 9)
p slice_wi_ewo_collect([1, 2, -3, 4, 5], 2, 9)
p cons_ewi_ewo_count_up([3, 1, 4, 1, 5])
p cons_ewi_ewo_count_up([3, 9, -1, 7])
p range_slice_wio_ewo_index(1, 9, 2, 10, 5, 9)
p range_slice_wio_ewo_index(1, 9, 2, 0, 5, 2)
p range_cons_wi_ewo_find(1, 5, 3)
p range_cons_wi_ewo_find(1, 5, 9)
p range_cons_wi_ewo_find(-1, 5, 2)
