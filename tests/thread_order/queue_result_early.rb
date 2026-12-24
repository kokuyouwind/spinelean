q = Queue.new
out = []
t = Thread.new { out << q.pop }
q << 1
p out
t.join
