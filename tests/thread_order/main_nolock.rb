m = Mutex.new
n = 0
t = Thread.new { 100.times { m.synchronize { n += 1 } } }
n += 1
t.join
p n
