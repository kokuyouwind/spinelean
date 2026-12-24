a = Queue.new
b = Queue.new
out = []
t = Thread.new { out << a.pop }
u = Thread.new { out << b.pop }
a << 1
b << 2
t.join
u.join
p out
