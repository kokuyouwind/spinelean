a = [3, 1, 2]
t = Thread.new { a.first }
a.sort!
p t.value
