x = 1
t = Thread.new { x }
x, y = 5, 6
p t.value, y
