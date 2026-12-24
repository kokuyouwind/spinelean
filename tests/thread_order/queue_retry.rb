q = Queue.new
n = 0
begin
  n += 1
  t = Thread.new { q << n; 1 }
  raise "x" if n < 3
rescue
  retry
end
t.join
p q.pop, q.pop
