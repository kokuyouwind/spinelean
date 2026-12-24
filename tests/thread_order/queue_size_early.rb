q = Queue.new
t = Thread.new { 5.times { |i| q << i }; 1 }
p q.size
t.join
