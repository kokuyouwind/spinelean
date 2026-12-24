q = Queue.new
t = Thread.new { q << 1 }
u = t.value
v = Thread.new { q.pop }
p u.size, v.value
