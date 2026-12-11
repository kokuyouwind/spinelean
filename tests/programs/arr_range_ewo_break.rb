# 配列・Range の each_with_object(memo) の Enumerator に、利用者の break で抜ける述語・count・find_index を重ねる
# （docs/decisions/2026-12-12-ewo-enumr-break.md）。memo を書き換えるブロックでは、break で抜けたときの memo の中身も決まる

# k より大きい要素があるか。先に負の要素に出会ったら break でその要素を返す
def arr_ewo_any_brk(xs, k)
  xs.each_with_object(k).any? { |x, m| break x if x < 0; x > m }
end

# 要素を k と比べて数える。先に 0 に出会ったら break で -1 を返す
def arr_ewo_count_brk(xs, k)
  xs.each_with_object(k).count { |x, m| break -1 if x == 0; x > m }
end

# k と等しい値の位置。先に負の値に出会ったら break で nil を返す
def range_ewo_index_brk(lo, up, k)
  (lo..up).each_with_object(k).find_index { |x, m| break nil if x < 0; x == m }
end

# どの値も k 未満か。先に 0 に出会ったら break でその値を返す
def range_ewo_all_brk(lo, up, k)
  (lo..up).each_with_object(k).all? { |x, m| break x if x == 0; x < m }
end

# memo の配列に要素を足していき、t より大きい要素を足したら止まる（any? が true）。先に負の要素に出会ったら
# break で nil を返す。最後に足した数を返す
def collect_until(xs, t)
  m = []
  xs.each_with_object(m).any? { |x, w| break nil if x < 0; w << x; x > t }
  m.size
end

p arr_ewo_any_brk([1, 2, 3], 2)
p arr_ewo_any_brk([1, 2, 3], 5)
p arr_ewo_any_brk([1, -4, 9], 5)
p arr_ewo_any_brk([], 0)
p arr_ewo_count_brk([1, 5, 7], 4)
p arr_ewo_count_brk([5, 0, 7], 4)
p arr_ewo_count_brk([], 4)
p range_ewo_index_brk(1, 5, 3)
p range_ewo_index_brk(1, 5, 9)
p range_ewo_index_brk(-2, 5, 3)
p range_ewo_all_brk(1, 4, 9)
p range_ewo_all_brk(1, 4, 3)
p range_ewo_all_brk(-1, 4, 9)
p range_ewo_all_brk(5, 4, 0)
p collect_until([1, 2, 3], 9)
p collect_until([1, 7, 3], 5)
p collect_until([1, 2, -1, 8], 5)
p collect_until([], 5)
