m = Mutex.new
n = ""
ts = %w[a b].map { |f| Thread.new { m.synchronize { n += f } } }
ts.each(&:join)
p n
