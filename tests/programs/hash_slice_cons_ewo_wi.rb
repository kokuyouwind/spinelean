# Hash の each_slice・each_cons の Enumerator に each_with_object と with_index・each_with_index を両方重ね、
# ブロックの分解の引数で区切り・窓と memo と番号を受け取る（docs/decisions/2026-12-12-hash-slice-cons-ewo-wi.md）。
# hash_slice_cons_ewo_memo.rb の形に番号を足したもの。前の2つは each_with_object の上に with_index（|(s, w), i|）、
# 後の2つは with_index の上に each_with_object（|(s, i), w|）

# Hash を k 組ずつに区切り、区切りの最初の組の値を memo に足していく。その値が t + i（i は 1 から数える番号）より大きい区切りを
# 足したら止まる（any? が true）。先に最初の組の値が負の区切りに出会ったら足さずに break で nil を返す。最後に足した数を返す
def hash_slice_wi_collect(h, k, t)
  m = []
  h.each_slice(k).each_with_object(m).with_index(1).any? { |(s, w), i| break nil if s[0][1] < 0; w << s[0][1]; s[0][1] > t + i }
  m.size
end

# 2組ずつの窓の最初の組の値を memo に足してから memo の i 番目（いま足した値）と窓の2つ目の組の値を比べ、2つ目のほうが大きい窓を数える。
# 先に最初の組の値が負の窓に出会ったら break で -1 を返す
def hash_cons_ewi_count_up(h)
  m = []
  h.each_cons(2).each_with_object(m).each_with_index.count { |(s, w), i| break -1 if s[0][1] < 0; w << s[0][1]; s[1][1] > w[i] }
end

# Hash を k 組ずつに区切り、番号（o から数える）を memo に足していき、最初の組の値が u の区切りで止まる（find_index）。
# 先にその値が t より大きい区切りに出会ったら足さずに break で nil を返す。最後に足した数を返す
def hash_slice_wio_ewo_index(h, k, o, u, t)
  m = []
  h.each_slice(k).with_index(o).each_with_object(m).find_index { |(s, i), w| break nil if s[0][1] > t; w << i; s[0][1] == u }
  m.size
end

# 2組ずつの窓の2つ目の組の値を memo に足していき、その値が t より大きい窓を足したら止まって組 [[窓, 番号], memo] を返す（find）。
# 先に最初の組の値が負の窓に出会ったら break で nil を返す
def hash_cons_wi_ewo_find(h, t)
  m = []
  h.each_cons(2).with_index(1).each_with_object(m).find { |(s, i), w| break nil if s[0][1] < 0; w << s[1][1]; s[1][1] > t }
end

h = { 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }
g = { 1 => 3, 2 => 9, 3 => -1, 4 => 7 }
p hash_slice_wi_collect(h, 2, 0)
p hash_slice_wi_collect(h, 2, 9)
p hash_slice_wi_collect(g, 2, 99)
p hash_cons_ewi_count_up(h)
p hash_cons_ewi_count_up(g)
p hash_slice_wio_ewo_index(h, 2, 10, 5, 9)
p hash_slice_wio_ewo_index(h, 2, 0, 5, 3)
p hash_cons_wi_ewo_find(h, 3)
p hash_cons_wi_ewo_find(h, 9)
p hash_cons_wi_ewo_find(g, 99)
