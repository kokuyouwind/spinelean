# 段階52: 外部イテレータ（Enumerator#next と loop）で配列を回す。
# next の一般の仕様と loop の一般の仕様から、どんな整数の配列でも和になることを証明する（lean/SpinelSem/Specs/EnumExtSum.lean）
def ext_sum(xs)
  e = xs.each
  t = 0
  loop do
    t += e.next
  end
  t
end

p ext_sum([3, 1, 4, 1, 5])
p ext_sum([])
p ext_sum([-7, 10])
