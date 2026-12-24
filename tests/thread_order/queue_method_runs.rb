def go(q, i) = Thread.new { q << i; 1 }
q = Queue.new
ts = [go(q, 1), go(q, 2)]
ts.each(&:join)
p q.pop, q.pop
