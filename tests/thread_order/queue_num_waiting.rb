q = Queue.new
t = Thread.new { q.pop }
p q.num_waiting
q << 1
t.join
