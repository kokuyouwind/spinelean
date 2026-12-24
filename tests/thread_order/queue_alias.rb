q = Queue.new
r = q
t = Thread.new { q << 1; 1 }
r << 2
t.join
p q.pop, q.pop
