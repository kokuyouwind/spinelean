# Hash の each_with_object(memo)（ブロックなし）の Enumerator の any? のブロックを例外で抜けても、Hash の「動いている each の数」は戻る。
# 戻っていなければ、そのあとの新しいキーの追加は RuntimeError になる（docs/decisions/2026-12-09-pred-exc-restore.md）。

# 値が memo より大きい組があるかを調べる。先に負の値に出会ったら IndexError で抜けて nil のまま。そのあと memo をキーにして 0 を足す
def any_raise_add(h, k)
  found = nil
  begin
    found = h.each_with_object(k).any? { |kv, m| raise IndexError if kv[1] < 0; kv[1] > m }
  rescue IndexError
  end
  h[k] = 0
  found
end

h = { 1 => 5, 2 => -1, 3 => 7 }
p any_raise_add(h, 6)
p h.size
p any_raise_add({ 1 => 5, 2 => 9, 3 => -1 }, 6)
p any_raise_add({ 1 => 5, 2 => 1 }, 6)
p any_raise_add({}, 0)
