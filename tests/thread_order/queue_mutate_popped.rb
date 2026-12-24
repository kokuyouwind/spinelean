q = Queue.new
t = Thread.new { a = [1]; q << a; sleep 0.001; a.size }
q.pop << 2
p t.value
