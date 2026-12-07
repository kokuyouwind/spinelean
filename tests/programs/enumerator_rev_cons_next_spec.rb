# 段階130: Integer の times の Enumerator の reverse_each の Enumerator を each_cons で包み、next で回す仕様
# （docs/decisions/2026-12-07-enumerator-rev-cons-next.md）。
# next は呼ぶたびに受け手の Enumerator を最初から回し直すが、Integer の times は何度回しても同じ値を返すので、
# CRuby の Fiber の next と同じ窓の列になる

# n - 1 から 0 までの長さ w の窓を、next で最後まで回したときの窓の数
def rev_cons_count(n, w)
  e = n.times.reverse_each.each_cons(w)
  cnt = 0
  loop do
    e.next
    cnt += 1
  end
  cnt
end

# n - 1 から 0 までの長さ w の窓のうち、最初の窓
def first_rev_cons(n, w)
  n.times.reverse_each.each_cons(w).next
end

p rev_cons_count(5, 2), rev_cons_count(6, 6), rev_cons_count(3, 4), rev_cons_count(0, 1), rev_cons_count(-2, 1)
p first_rev_cons(5, 2), first_rev_cons(4, 4)
