# 段階128: Integer の times の Enumerator の reverse_each の Enumerator を next で回す仕様
# （docs/decisions/2026-12-07-enumerator-rev-next.md）。
# next は呼ぶたびに受け手の Enumerator を最初から回し直すが、Integer の times は何度回しても同じ値を返すので、
# CRuby の Fiber の next と同じ値の列になる

# 0 から n - 1 までを後ろから、next で最後まで回したときの回数
def rev_count(n)
  e = n.times.reverse_each
  cnt = 0
  loop do
    e.next
    cnt += 1
  end
  cnt
end

# 0 から n - 1 までを後ろから回したときの、最初の値
def first_rev(n)
  n.times.reverse_each.next
end

p rev_count(5), rev_count(1), rev_count(0), rev_count(-3)
p first_rev(5), first_rev(1)
