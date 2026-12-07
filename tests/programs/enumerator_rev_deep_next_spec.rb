# Integer の times の Enumerator を reverse_each で3段包み、next で回す仕様
# docs/decisions/2026-12-07-enumerator-rev-deep-next.md 。
# 後ろから3回並べ直すので、next は n - 1 から 0 までを順に返す

# n.times.reverse_each.reverse_each.reverse_each を next で最後まで回した回数
def rev3_count(n)
  e = n.times.reverse_each.reverse_each.reverse_each
  cnt = 0
  loop do
    e.next
    cnt += 1
  end
  cnt
end

# n.times.reverse_each.reverse_each.reverse_each を next で最後まで回したとき、最後に返った値
def rev3_last(n)
  e = n.times.reverse_each.reverse_each.reverse_each
  x = nil
  loop do
    x = e.next
  end
  x
end

p rev3_count(5), rev3_count(1), rev3_count(0), rev3_count(-3)
p rev3_last(5), rev3_last(1), rev3_last(0)
