# Hash の each（ブロックなし）の Enumerator の any?・uniq のブロックを例外で抜けても、Hash の「動いている each の数」は戻る。
# 戻っていなければ、そのあとの新しいキーの追加は RuntimeError になる（docs/decisions/2026-12-10-one-value-pred-uniq-tx.md）。

# 値が k より大きい組があるかを調べる。先に負の値に出会ったら IndexError で抜けて nil のまま。そのあと k をキーにして 0 を足す
def any_raise_add(h, k)
  found = nil
  begin
    found = h.each.any? { |kv| raise IndexError if kv[1] < 0; kv[1] > k }
  rescue IndexError
  end
  h[k] = 0
  found
end

# キーが k より大きいかどうかで分けて1つずつ残す。負の値に出会ったら IndexError で抜けて nil のまま。そのあと k をキーにして 0 を足す
def uniq_raise_add(h, k)
  r = nil
  begin
    r = h.each.uniq { |kv| raise IndexError if kv[1] < 0; kv[0] > k }
  rescue IndexError
  end
  h[k] = 0
  r
end

h = { 1 => 5, 2 => -1, 3 => 7 }
p any_raise_add(h, 6)
p h.size
p any_raise_add({ 1 => 5, 2 => 9, 3 => -1 }, 6)
p any_raise_add({ 1 => 5, 2 => 1 }, 6)
p any_raise_add({}, 0)
g = { 1 => 5, 4 => 1, 3 => 7 }
p uniq_raise_add(g, 2)
p g.size
p uniq_raise_add({ 1 => 5, 2 => -1 }, 2)
p uniq_raise_add({}, 2)
