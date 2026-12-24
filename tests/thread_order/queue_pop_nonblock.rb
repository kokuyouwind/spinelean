q = Queue.new
t = Thread.new { q << 1; 1 }
begin
  p q.pop(true)
rescue ThreadError
  p :empty
end
t.join
