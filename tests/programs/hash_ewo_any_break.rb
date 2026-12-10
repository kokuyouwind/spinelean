# Hash の each_with_object(memo)（ブロックなし）の Enumerator の any? のブロックを利用者の break で抜けても、
# Hash の「動いている each の数」は戻る。戻っていなければ、そのあとの新しいキーの追加は RuntimeError になる
# （docs/decisions/2026-12-10-two-value-pred-break.md）。

# 値が memo より大きい組があるかを調べる。先に負の値に出会ったら break で nil を返す。そのあと memo をキーにして 0 を足す
def any_break_add(h, k)
  r = h.each_with_object(k).any? { |kv, m| break nil if kv[1] < 0; kv[1] > m }
  h[k] = 0
  r
end

h = { 1 => 5, 2 => -1, 3 => 7 }
p any_break_add(h, 6)
p h.size
p any_break_add({ 1 => 5, 2 => 9, 3 => -1 }, 6)
p any_break_add({ 1 => 5, 2 => 1 }, 6)
p any_break_add({}, 0)
