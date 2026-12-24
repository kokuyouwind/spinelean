# 足す値が、足し込んでいる途中の値による
m = Mutex.new
h = {a: 0}
ts = 2.times.map { |k| Thread.new { m.synchronize { h[:a] += h[:a] + k } } }
ts.each(&:join); p h
