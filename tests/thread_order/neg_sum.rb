m = Mutex.new
n = 0
v = -5
ts = [Thread.new { m.synchronize { n += v } }, Thread.new { m.synchronize { n += 1 } }]
ts.each(&:join)
p n
