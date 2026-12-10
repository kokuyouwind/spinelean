# Hash の each_slice(n)（ブロックなし）の Enumerator の any? のブロックを利用者の break で抜けても、
# Hash の「動いている each の数」は戻る。戻っていなければ、そのあとの新しいキーの追加は RuntimeError になる
# （docs/decisions/2026-12-10-one-value-pred-break.md）。

# 区切りの最初の組の値が k より大きい区切りがあるかを調べる。先に負の値に出会ったら break で nil を返す。
# そのあと k をキーにして 0 を足す
def slice_any_break_add(h, n, k)
  r = h.each_slice(n).any? { |s| break nil if s[0][1] < 0; s[0][1] > k }
  h[k] = 0
  r
end

h = { 1 => 5, 2 => 1, 3 => 7 }
p slice_any_break_add(h, 2, 6)
p h.size
p slice_any_break_add({ 1 => 5, 2 => -1, 3 => 9 }, 1, 6)
p slice_any_break_add({ 1 => 5, 2 => 9 }, 2, 6)
p slice_any_break_add({}, 3, 0)
