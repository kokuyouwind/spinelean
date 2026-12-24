done = false
r = 0
t = Thread.new { r = 1; done = true }
Thread.pass until done
p r
