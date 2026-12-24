q = Queue.new
t = Thread.new { a = [1]; q << a; sleep 0.001; a.size }
x = q.pop
x << 2
p t.value
