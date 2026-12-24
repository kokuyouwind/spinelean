q = Queue.new
qs = [q]
t = Thread.new { q << 1; 1 }
qs[0] << 2
t.join
p q.pop, q.pop
