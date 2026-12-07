# Integer の times の Enumerator の reverse_each の Enumerator を、さらに reverse_each で包み、next で回す仕様
# docs/decisions/2026-12-07-enumerator-rev-rev-next.md 。
# 後ろから2回並べ直すので、next は 0 から n - 1 までを順に返す

# n.times.reverse_each.reverse_each を next で最後まで回した回数
def rev_rev_count(n)
  e = n.times.reverse_each.reverse_each
  cnt = 0
  loop do
    e.next
    cnt += 1
  end
  cnt
end

# n.times.reverse_each.reverse_each を next で最後まで回したとき、最後に返った値
def rev_rev_last(n)
  e = n.times.reverse_each.reverse_each
  x = nil
  loop do
    x = e.next
  end
  x
end

p rev_rev_count(5), rev_rev_count(1), rev_rev_count(0), rev_rev_count(-3)
p rev_rev_last(5), rev_rev_last(1), rev_rev_last(0)
