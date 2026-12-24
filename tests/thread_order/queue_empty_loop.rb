q = Queue.new
t = Thread.new { 5.times { |i| q << i }; 1 }
got = []
got << q.pop until q.empty?
t.join
p got
