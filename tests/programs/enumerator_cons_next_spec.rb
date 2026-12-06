# 段階127: Integer の times の Enumerator の each_cons の Enumerator を next で回す仕様
# （docs/decisions/2026-12-07-enumerator-cons-next.md）。
# next は呼ぶたびに受け手の Enumerator を最初から回し直すが、Integer の times は何度回しても同じ値を返すので、
# CRuby の Fiber の next と同じ窓の列になる

# 0 から n - 1 までの長さ w の窓を、next で最後まで回したときの窓の数
def cons_count(n, w)
  e = n.times.each_cons(w)
  cnt = 0
  loop do
    e.next
    cnt += 1
  end
  cnt
end

# 0 から n - 1 までの長さ w の窓の、最初の窓
def first_cons(n, w)
  n.times.each_cons(w).next
end

p cons_count(5, 2), cons_count(6, 6), cons_count(3, 4), cons_count(0, 1), cons_count(-2, 1)
p first_cons(5, 2), first_cons(4, 4)
