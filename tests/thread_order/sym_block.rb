a = [[1], [2]]
ts = 2.times.map { Thread.new { a.each(&:pop); 0 } }
u = Thread.new { a.map(&:size) }
ts.each(&:join)
p u.value
