a = []
add = a.method(:push)
ts = 2.times.map { |i| Thread.new { [i].each(&add) } }
ts.each(&:join)
p a
