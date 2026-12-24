q = Queue.new
t = Thread.new { q << 1; 1 }
q.then { |z| z << 2 }
t.join
p q.pop, q.pop
