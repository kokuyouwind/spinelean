a = [1]
t = Thread.new { a.size }
Thread.new { a << 2 }.join
p t.value
