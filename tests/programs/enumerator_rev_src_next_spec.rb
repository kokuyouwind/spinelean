# Range の each の Enumerator を reverse_each で3段包み、next で回す仕様
# docs/decisions/2026-12-07-enumerator-rev-src.md 。
# 後ろから3回並べ直すので、next は hi から lo までを順に返す

# (lo..hi).each.reverse_each.reverse_each.reverse_each を next で最後まで回した回数
def rrev3_count(lo, hi)
  e = (lo..hi).each.reverse_each.reverse_each.reverse_each
  cnt = 0
  loop do
    e.next
    cnt += 1
  end
  cnt
end

# (lo..hi).each.reverse_each.reverse_each.reverse_each を next で最後まで回したとき、最後に返った値
def rrev3_last(lo, hi)
  e = (lo..hi).each.reverse_each.reverse_each.reverse_each
  x = nil
  loop do
    x = e.next
  end
  x
end

# 配列の each の Enumerator を reverse_each で2段包み、each_with_index で回す
def arev2_wsum(a)
  t = 0
  a.each.reverse_each.reverse_each.each_with_index { |x, i| t += x * i }
  t
end

p rrev3_count(3, 7), rrev3_count(-2, -2), rrev3_count(5, 1)
p rrev3_last(3, 7), rrev3_last(-2, -2), rrev3_last(5, 1)
p arev2_wsum([4, 5, 6]), arev2_wsum([])
