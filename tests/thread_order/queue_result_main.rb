q = Queue.new
out = []
t = Thread.new { out << q.pop }
q << 1
out << 0
t.join
p out
