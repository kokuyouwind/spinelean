class B; def initialize(a); @a = a; end; def add(v) = @a << v; end
s = []
ts = 2.times.map { |i| Thread.new { B.new(s).add(i) } }
ts.each(&:join)
p s
