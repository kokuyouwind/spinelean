q = Queue.new
out = []
o = out
t = Thread.new { out << q.pop }
q << 1
p o
t.join
