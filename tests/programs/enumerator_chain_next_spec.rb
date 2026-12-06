# 段階126: Integer の times の Enumerator の each_slice の Enumerator を next で回す仕様
# （docs/decisions/2026-12-07-enumerator-chain-next.md）。
# next は呼ぶたびに受け手の Enumerator を最初から回し直すが、Integer の times は何度回しても同じ値を返すので、
# CRuby の Fiber の next と同じ区切りの列になる

# 0 から n - 1 までを w 個ずつ組にして、next で最後まで回したときの組の数
def slice_count(n, w)
  e = n.times.each_slice(w)
  cnt = 0
  loop do
    e.next
    cnt += 1
  end
  cnt
end

# 0 から n - 1 までを w 個ずつ組にしたときの、最初の組
def first_slice(n, w)
  n.times.each_slice(w).next
end

p slice_count(5, 2), slice_count(6, 3), slice_count(0, 4), slice_count(-2, 1)
p first_slice(5, 2), first_slice(2, 7)
