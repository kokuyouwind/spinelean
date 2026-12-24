q = Queue.new
t = Thread.new { u = Thread.new { q << 1; 1 }; q << 2; u.value }
t.join
p q.pop, q.pop
