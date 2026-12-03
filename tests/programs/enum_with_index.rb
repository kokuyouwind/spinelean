# 段階55: with_index で重ねた Enumerator を next で回す。
# with_index の Enumerator は値と添字の組を毎回新しい配列にして渡すので、next のたびにヒープが伸びる。
# ヒープが伸びてよい形の next の一般の仕様と、with_index の Enumerator がその前提を満たすことから、
# どんな Integer の配列でも「要素 × (添字 + 1)」の和になることを証明する（lean/SpinelSem/Specs/EnumWithIndex.lean）
def weighted_sum(xs)
  e = xs.each.with_index(1)
  t = 0
  loop do
    pair = e.next
    t += pair[0] * pair[1]
  end
  t
end

def char_positions(s)
  e = s.each_char.with_index
  r = []
  loop do
    pair = e.next
    r << pair[1]
  end
  r
end

p weighted_sum([3, 1, 4])
p weighted_sum([])
p weighted_sum([5, -2])
p char_positions("abc")
p char_positions("")
