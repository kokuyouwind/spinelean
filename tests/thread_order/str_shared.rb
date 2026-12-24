s = +"a"
t = Thread.new { x = s; x << "b"; x }
u = Thread.new { s.size }
p t.value, u.value
