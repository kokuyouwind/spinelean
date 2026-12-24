m = Mutex.new
n = 0
ts = 2.times.map { Thread.new { m.synchronize { n += 1 } } }
p ts.map(&:value)
