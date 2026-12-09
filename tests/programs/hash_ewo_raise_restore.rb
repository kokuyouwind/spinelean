# Hash の each_with_object(memo)（ブロックなし）の Enumerator の map・count のブロックを例外で抜けても、Hash の「動いている each の数」は戻る。
# 戻っていなければ、そのあとの新しいキーの追加は RuntimeError になる（docs/decisions/2026-12-09-tmp-write-exc-restore.md）。

# 値を集める。memo より大きい値に出会ったら IndexError で抜けて nil のまま。そのあと memo をキーにして 0 を足す
def map_raise_add(h, k)
  r = nil
  begin
    r = h.each_with_object(k).map { |kv, m| raise IndexError if kv[1] > m; kv[1] }
  rescue IndexError
  end
  h[k] = 0
  r
end

# 正の値を数える。memo より大きい値に出会ったら IndexError で抜けて -1 のまま。そのあと memo をキーにして 0 を足す
def count_raise_add(h, k)
  c = -1
  begin
    c = h.each_with_object(k).count { |kv, m| raise IndexError if kv[1] > m; kv[1] > 0 }
  rescue IndexError
  end
  h[k] = 0
  c
end

h = { 1 => 5, 2 => 1, 3 => 7 }
p map_raise_add(h, 6)
p h.size
p map_raise_add({ 1 => 5, 2 => -1 }, 6)
p map_raise_add({}, 0)
g = { 1 => 5, 2 => -1, 3 => 7 }
p count_raise_add(g, 6)
p g.size
p count_raise_add({ 1 => 5, 2 => -1 }, 6)
