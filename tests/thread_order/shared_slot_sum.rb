# 2本が同じ番号に足す
out = Array.new(4, 0)
ts = 4.times.map { |i| Thread.new { out[i] = i; out[0] } }
p ts.map(&:value)
