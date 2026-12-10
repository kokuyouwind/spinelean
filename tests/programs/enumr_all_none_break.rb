# Enumerator の all?・none? のブロックを利用者の break で抜けると、all?・none? はその値で止まる
# （docs/decisions/2026-12-11-all-none-break.md）。Hash の Enumerator では、break のあとも Hash の
# 「動いている each の数」が戻るので、そのあとの新しいキーの追加は RuntimeError にならない

# 要素がどれも t 未満か。先に負の要素に出会ったら break でその添字を返す
def ewi_all_below(xs, t)
  xs.each_with_index.all? { |x, i| break i if x < 0; x < t }
end

# 1 から数えた番号と等しい要素がないか。先に負の要素に出会ったら break で nil を返す
def wi_none_fixed(xs)
  xs.each.with_index(1).none? { |x, i| break nil if x < 0; x == i }
end

# 組の値がどれも k 以下か（k より大きい組がないか）。先に負の値に出会ったら break で nil を返す。
# そのあと k をキーにして 0 を足す
def ewo_none_break_add(h, k)
  r = h.each_with_object(k).none? { |kv, m| break nil if kv[1] < 0; kv[1] > m }
  h[k] = 0
  r
end

p ewi_all_below([1, 2, 3], 5)
p ewi_all_below([1, 7, -1], 5)
p ewi_all_below([1, -2, 7], 5)
p ewi_all_below([], 0)
p wi_none_fixed([3, 5, 7])
p wi_none_fixed([3, 2, -1])
p wi_none_fixed([3, -1, 3])
p wi_none_fixed([])
h = { 1 => 5, 2 => 1, 3 => 7 }
p ewo_none_break_add(h, 6)
p h.size
p ewo_none_break_add({ 1 => 5, 2 => -1, 3 => 9 }, 6)
p ewo_none_break_add({ 1 => 5, 2 => 6 }, 6)
p ewo_none_break_add({}, 0)
