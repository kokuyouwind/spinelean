# Hash の each_slice(n)・each_cons(n)（ブロックなし）の Enumerator の map のブロックを例外・break で抜けても、
# Hash の「動いている each の数」は戻る。戻っていなければ、そのあとの新しいキーの追加は RuntimeError になる
# （docs/decisions/2026-12-09-map-one-etx.md）。

# 区切りの最初の組の値を集める。k より大きい値に出会ったら IndexError で抜けて nil のまま。そのあと k をキーにして 0 を足す
def slice_map_raise_add(h, n, k)
  r = nil
  begin
    r = h.each_slice(n).map { |s| raise IndexError if s[0][1] > k; s[0][1] }
  rescue IndexError
  end
  h[k] = 0
  r
end

# 窓の最初の組のキーを集める。値が k より大きい窓に出会ったら break で nil を返す。そのあと k をキーにして 0 を足す
def cons_map_break_add(h, n, k)
  r = h.each_cons(n).map { |w| break nil if w[0][1] > k; w[0][0] }
  h[k] = 0
  r
end

h = { 1 => 5, 2 => 1, 3 => 7 }
p slice_map_raise_add(h, 2, 6)
p h.size
p slice_map_raise_add({ 1 => 5, 2 => 9, 3 => -1 }, 2, 6)
p slice_map_raise_add({}, 3, 0)
g = { 1 => 5, 2 => 1, 3 => 7, 4 => 2 }
p cons_map_break_add(g, 2, 6)
p g.size
p cons_map_break_add({ 1 => 5, 2 => -1, 3 => 9 }, 2, 6)
p cons_map_break_add({ 1 => 5 }, 2, 0)
