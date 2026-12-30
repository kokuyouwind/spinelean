# いくつかのスレッドが入れた Queue を、順によらない形で取り出す（docs/decisions/2026-12-30-block-and-file-stops.md）

q = Queue.new
ts = (1..3).map { |i| Thread.new(i) { |k| 2.times { |j| q << k * 10 + j } } }
s = 0
6.times { s += q.pop }
ts.each(&:join)
p s, q.size
2.times { |i| Thread.new { q << "x#{i}" } }
p 2.times.map { q.pop }.sort
