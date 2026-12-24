a = [1, 2]
b = a
t = Thread.new { a.sum }
u = Thread.new { a.size }
b << 3
p t.value, u.value
