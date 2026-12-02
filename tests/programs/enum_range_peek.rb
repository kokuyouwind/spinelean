# 段階53: Range の Enumerator を peek と next で回し、rewind してから next でもう一度回す。
# next・peek・rewind の一般の仕様から、どんな Range でも要素の和の2倍になることを証明する（lean/SpinelSem/Specs/EnumRangePeek.lean）
def twice_sum(lo, hi)
  e = (lo..hi).each
  t = 0
  loop do
    t += e.peek
    e.next
  end
  e.rewind
  loop do
    t += e.next
  end
  t
end

p twice_sum(1, 4)
p twice_sum(5, 3)
p twice_sum(-3, 1)
