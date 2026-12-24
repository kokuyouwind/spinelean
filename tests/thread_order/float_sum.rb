m = Mutex.new
n = 0
ts = [0.1, 0.2, 0.3].map { |f| Thread.new { m.synchronize { n += f } } }
ts.each(&:join)
p n
