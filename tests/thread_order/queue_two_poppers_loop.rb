q = Queue.new
ts = 2.times.map { Thread.new { q.pop } }
q << 1 << 2
p ts.map(&:value)
