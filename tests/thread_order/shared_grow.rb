# 配列の終わりの外に書く順
out = []
ts = 4.times.map { |i| Thread.new { out[i] = i } }
ts.each(&:join)
p out
