a = [[1], [2]]
t = Thread.new { b = a.dup; b[0] << 9; b.size }
u = Thread.new { a[0].size }
p t.value, u.value
