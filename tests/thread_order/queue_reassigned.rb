q = Queue.new
t = Thread.new { sleep 0.001; q << 1; 1 }
q = Queue.new
q << 2
p t.value, q.size
