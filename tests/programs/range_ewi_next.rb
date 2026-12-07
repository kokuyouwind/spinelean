# ブロックなしの (a..b).each_with_index の Enumerator を next で最後まで回す。
# Enumerator は要素と添字の組を毎回新しい配列 [x, i] にして渡すので、next のたびにヒープが伸びる。
# どんな Integer の Range でも「要素 × 添字」の和になることを証明する（lean/SpinelSem/Specs/RangeEwiNext.lean）
def range_isum(a, b)
  e = (a..b).each_with_index
  t = 0
  loop do
    pair = e.next
    t += pair[0] * pair[1]
  end
  t
end

p range_isum(5, 8)
p range_isum(3, 1)
p range_isum(-2, 2)
