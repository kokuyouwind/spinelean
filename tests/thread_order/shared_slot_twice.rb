# 2本のスレッドが同じ番号に書く
out = Array.new(4, 0)
ts = 4.times.map { |i| Thread.new { out[0] = i } }
ts.each(&:join)
p out
