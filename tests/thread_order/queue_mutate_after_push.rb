q = Queue.new
t = Thread.new { a = [1]; q << a; a << 2; 1 }
p q.pop
t.join
