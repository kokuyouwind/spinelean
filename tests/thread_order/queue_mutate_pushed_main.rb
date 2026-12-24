q = Queue.new
t = Thread.new { q.pop.size }
a = [1]
q << a
a << 2
p t.value
