# Hash に新しいキーを足す順
m = Mutex.new
h = Hash.new(0)
h[0] = 1
ts = 4.times.map { |i| Thread.new { m.synchronize { h[i] += 1 } } }
ts.each(&:join)
p h
