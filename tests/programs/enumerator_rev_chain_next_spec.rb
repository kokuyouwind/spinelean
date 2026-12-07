# 段階129: Integer の times の Enumerator の reverse_each の Enumerator を each_slice で包み、next で回す仕様
# （docs/decisions/2026-12-07-enumerator-rev-chain-next.md）。
# next は呼ぶたびに受け手の Enumerator を最初から回し直すが、Integer の times は何度回しても同じ値を返すので、
# CRuby の Fiber の next と同じ区切りの列になる

# n - 1 から 0 までを w 個ずつ組にして、next で最後まで回したときの組の数
def rev_slice_count(n, w)
  e = n.times.reverse_each.each_slice(w)
  cnt = 0
  loop do
    e.next
    cnt += 1
  end
  cnt
end

# n - 1 から 0 までを w 個ずつ組にしたときの、最初の組
def first_rev_slice(n, w)
  n.times.reverse_each.each_slice(w).next
end

p rev_slice_count(5, 2), rev_slice_count(6, 3), rev_slice_count(0, 4), rev_slice_count(-2, 1)
p first_rev_slice(5, 2), first_rev_slice(2, 7)
