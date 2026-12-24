q = Queue.new
t = Thread.new { q << 1; 1 }
p q.pop(timeout: 0)
t.join
