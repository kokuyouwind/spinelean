# 同じ Mutex の中の足し算の値を使う
m = Mutex.new
h = {a: 0}
ts = 2.times.map { |k| Thread.new { v = m.synchronize { h[:a] += 1 }; v } }
p ts.map(&:value)
