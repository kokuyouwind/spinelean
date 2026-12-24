# 集めている途中の数を、スレッドの中で見る
m = Mutex.new
got = []
z = 0
ts = 2.times.map { |k| Thread.new { m.synchronize { got << 0; p got.size } } }
ts.each(&:join)
