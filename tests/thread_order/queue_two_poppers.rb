q = Queue.new
a = Thread.new { q.pop }
b = Thread.new { q.pop }
q << 1 << 2
p a.value, b.value
