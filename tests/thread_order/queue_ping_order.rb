q = Queue.new
x = 0
t = Thread.new { q << 1; x }
q.pop
x = 5
p t.value
