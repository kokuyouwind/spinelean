q = Queue.new
f = -> { q << 1 }
t = Thread.new { f.call; 1 }
f.call
t.join
p q.size
