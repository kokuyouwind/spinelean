# Hash の each_with_object(memo)（ブロックなし）の Enumerator の any? が途中で止まっても、Hash の「動いている each の数」は戻る。
# 戻っていなければ、そのあとの新しいキーの追加は RuntimeError になる（docs/decisions/2026-12-09-tmp-write-break-restore.md）。

# 値が memo より大きい組があるかを調べてから、memo をキーにして 0 を足す
def any_then_add(h, k)
  found = h.each_with_object(k).any? { |kv, m| kv[1] > m }
  h[k] = 0
  found
end

h = { 1 => 5, 2 => 1, 3 => 7 }
p any_then_add(h, 6)
p h.size
p any_then_add({ 1 => 5, 2 => 1 }, 6)
p any_then_add({}, 0)
