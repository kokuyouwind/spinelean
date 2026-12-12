# memo が Hash の each_with_object の Enumerator（docs/decisions/2026-12-12-ewo-enumr-hash-memo.md）。
# 配列の memo の形（arr_range_ewo_memo.rb）を、ブロックが memo の Hash に w[k] = v で組を足す形に広げる。キーはどれも違う
# （Range の値か、その時点の memo の数）ので、組は足した順に並ぶ

# Range の値をキーにして memo に足していき、t より大きい値を足したら止まる（any? が true）。先に負の値に出会ったら break で
# nil を返す。最後に memo の組の数を返す
def range_mark_until(lo, up, t)
  m = {}
  (lo..up).each_with_object(m).any? { |x, w| break nil if x < 0; w[x] = true; x > t }
  m.size
end

# 要素をその時点の memo の数をキーにして足してから memo の 0 番（最初の要素）と比べ、それより大きい要素を数える。先に負の要素に
# 出会ったら break で -1 を返す
def count_over_first_h(xs)
  m = {}
  xs.each_with_object(m).count { |x, w| break -1 if x < 0; w[w.size] = x; x > w[0] }
end

# Range の値をキーにして memo に足していき、u を足したら止まる（find_index）。先に t より大きい値に出会ったら足さずに break で
# nil を返す。最後に memo の組の数を返す
def range_mark_index(lo, up, u, t)
  m = {}
  (lo..up).each_with_object(m).find_index { |x, w| break nil if x > t; w[x] = x; x == u }
  m.size
end

# 要素をその時点の memo の数をキーにして足していき、t より大きい要素を足したら止まって組 [x, memo] を返す（find）。先に負の要素に
# 出会ったら break で nil を返す
def collect_find_h(xs, t)
  m = {}
  xs.each_with_object(m).find { |x, w| break nil if x < 0; w[w.size] = x; x > t }
end

p range_mark_until(1, 5, 9)
p range_mark_until(1, 5, 2)
p range_mark_until(-1, 5, 2)
p range_mark_until(5, 1, 0)
p count_over_first_h([3, 1, 4, 1, 5])
p count_over_first_h([3, 9, -1, 7])
p count_over_first_h([])
p range_mark_index(1, 9, 4, 9)
p range_mark_index(1, 9, 4, 2)
p range_mark_index(1, 3, 7, 9)
p collect_find_h([1, 2, 3], 9)
p collect_find_h([1, 7, 3], 5)
p collect_find_h([1, -2, 8], 5)
p collect_find_h([], 5)
