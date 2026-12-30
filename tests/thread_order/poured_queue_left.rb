q = Queue.new
3.times { |i| Thread.new { q << i } }
p 2.times.map { q.pop }.sort
