# Hash の each_slice(n)・each_cons(n)（ブロックなし）の Enumerator の any?・uniq のブロックを例外・break で抜けても、
# Hash の「動いている each の数」は戻る。戻っていなければ、そのあとの新しいキーの追加は RuntimeError になる
# （docs/decisions/2026-12-10-hash-slice-cons-pred-uniq.md）。

# 区切りの最初の組の値が k より大きい区切りがあるかを調べる。先に負の値に出会ったら IndexError で抜けて nil のまま。
# そのあと k をキーにして 0 を足す
def slice_any_raise_add(h, n, k)
  found = nil
  begin
    found = h.each_slice(n).any? { |s| raise IndexError if s[0][1] < 0; s[0][1] > k }
  rescue IndexError
  end
  h[k] = 0
  found
end

# 窓の最初の組のキーが k より大きいかどうかで分けて1つずつ残す。最初の組の値が負の窓に出会ったら break で nil を返す。
# そのあと k をキーにして 0 を足す
def cons_uniq_break_add(h, n, k)
  r = h.each_cons(n).uniq { |w| break nil if w[0][1] < 0; w[0][0] > k }
  h[k] = 0
  r
end

h = { 1 => 5, 2 => 1, 3 => 7 }
p slice_any_raise_add(h, 2, 6)
p h.size
p slice_any_raise_add({ 1 => 5, 2 => -1, 3 => 9 }, 1, 6)
p slice_any_raise_add({ 1 => 5, 2 => 9 }, 2, 6)
p slice_any_raise_add({}, 3, 0)
g = { 1 => 5, 2 => 1, 3 => 7, 4 => 2 }
p cons_uniq_break_add(g, 2, 1)
p g.size
p cons_uniq_break_add({ 1 => 5, 2 => -1, 3 => 9 }, 2, 6)
p cons_uniq_break_add({ 1 => 5 }, 2, 0)
