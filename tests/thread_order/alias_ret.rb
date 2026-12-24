def me(x) = x
a = [1]
t = Thread.new { y = me(a); y << 2; y.size }
u = Thread.new { a.size }
p t.value, u.value
