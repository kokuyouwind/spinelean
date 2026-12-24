m = Mutex.new
n = 0
t = Thread.new { m.synchronize { n += 1 } }
p n
