q = Queue.new
t = Thread.new { 3.times { |i| q << i }; 1 }
q.close
p t.value
