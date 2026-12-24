a = [1]
t = Thread.new { a }
u = Thread.new { a.size }
t.value << 5
p u.value
