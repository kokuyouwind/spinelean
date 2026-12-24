# 待つ前に、集めた数を見る
m = Mutex.new
got = []
ts = 2.times.map { |k| Thread.new { m.synchronize { got << k } } }
p got.size
ts.each(&:join)
p got.size
