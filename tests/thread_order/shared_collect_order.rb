# 同じ Mutex の中で集めたものの並びを見る
m = Mutex.new
got = []
ts = 4.times.map { |i| Thread.new { m.synchronize { got << i } } }
ts.each(&:join)
p got
