# Hash の each_with_object(memo)（ブロックなし）の Enumerator の map・count のブロックを break で抜けても、Hash の「動いている each の数」は戻る。
# 戻っていなければ、そのあとの新しいキーの追加は RuntimeError になる（docs/decisions/2026-12-09-map-select-break.md）。

# 値を集める。memo より大きい値に出会ったら break で nil を返す。そのあと memo をキーにして 0 を足す
def map_then_add(h, k)
  r = h.each_with_object(k).map { |kv, m| break nil if kv[1] > m; kv[1] }
  h[k] = 0
  r
end

# 正の値を数える。memo より大きい値に出会ったら break で -1 を返す。そのあと memo をキーにして 0 を足す
def count_then_add(h, k)
  c = h.each_with_object(k).count { |kv, m| break -1 if kv[1] > m; kv[1] > 0 }
  h[k] = 0
  c
end

h = { 1 => 5, 2 => 1, 3 => 7 }
p map_then_add(h, 6)
p h.size
p map_then_add({ 1 => 5, 2 => -1 }, 6)
p map_then_add({}, 0)
g = { 1 => 5, 2 => -1, 3 => 7 }
p count_then_add(g, 6)
p g.size
p count_then_add({ 1 => 5, 2 => -1 }, 6)
