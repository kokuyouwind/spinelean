q = Queue.new
t = Thread.new { q.pop }
q << 1 << 2
p q.pop, t.value
