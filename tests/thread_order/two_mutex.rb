m = Mutex.new
k = Mutex.new
n = 0
ts = [Thread.new { m.synchronize { n += 1 } }, Thread.new { k.synchronize { n += 1 } }]
ts.each(&:join)
p n
