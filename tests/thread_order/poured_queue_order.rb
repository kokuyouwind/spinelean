q = Queue.new
3.times { |i| Thread.new { q << i } }
p 3.times.map { q.pop }
