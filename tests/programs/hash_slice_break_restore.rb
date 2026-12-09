# Hash の each_slice(n)・each_cons(n) のブロックを break で抜けても、Hash の「動いている each の数」は戻る。
# 戻っていなければ、そのあとの新しいキーの追加は RuntimeError になる（docs/decisions/2026-12-09-hash-break-restore.md）。

# 前から m 個の区切りを数えたら break で抜け、そのあと k をキーにして 0 を足す
def slice_count_then_add(h, n, m, k)
  c = 0
  h.each_slice(n) { |s| break if c >= m; c += 1 }
  h[k] = 0
  c
end

# 前から m 個の窓を数えたら break で抜け、そのあと k をキーにして 0 を足す
def cons_count_then_add(h, n, m, k)
  c = 0
  h.each_cons(n) { |w| break if c >= m; c += 1 }
  h[k] = 0
  c
end

h = { 1 => 2, 3 => 4, 5 => 6 }
p slice_count_then_add(h, 2, 1, 7)
p h.size
p slice_count_then_add({ 1 => 2 }, 1, 5, 3), slice_count_then_add({}, 2, 0, 1)
g = { 1 => 2, 3 => 4, 5 => 6, 7 => 8 }
p cons_count_then_add(g, 2, 2, 9)
p g.size
p cons_count_then_add({ 1 => 2 }, 2, 1, 3), cons_count_then_add({ 1 => 2, 3 => 4 }, 1, 0, 5)
