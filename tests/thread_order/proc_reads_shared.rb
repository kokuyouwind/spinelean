x = [1]
f = proc { x }
t = Thread.new { f.call.size }
x << 1
p t.value
