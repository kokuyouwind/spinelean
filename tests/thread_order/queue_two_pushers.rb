q = Queue.new
2.times { |i| Thread.new { q << i } }
p q.pop, q.pop
