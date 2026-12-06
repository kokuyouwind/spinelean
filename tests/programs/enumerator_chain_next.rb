# 段階126: Enumerator を受け手にした each_slice・each_cons・reverse_each の Enumerator の next・peek
# （docs/decisions/2026-12-07-enumerator-chain-next.md）。元をたどった受け手が Integer・Range・ArithmeticSequence なら、
# next のたびに最初から回し直しても CRuby の Fiber と同じ値になる
e = 5.times.each_slice(2)
p e.next
p e.peek
p e.next
p e.next
begin
  e.next
rescue StopIteration
  p :stop
end
e.rewind
p e.next
c = (1..4).each.each_cons(2)
p c.next
p c.next
p c.next
r = 3.times.reverse_each
p r.next
p r.next
p r.next
w = 6.times.each_slice(2).each_slice(2)
p w.next
p w.next
s = 1.step(10, 3).each_slice(2)
p s.next
p s.next
u = 2.upto(6).each_cons(3)
p u.next
p u.peek
d = 5.downto(1).each_slice(2)
p d.next
p d.next
t = (1..3).reverse_each.each_slice(2)
p t.next
p t.next
f = 0.5.step(2.0, 0.5).each_cons(2)
p f.next
n = 0
q = 7.times.each_slice(3)
loop do
  n += q.next.sum
end
p n
