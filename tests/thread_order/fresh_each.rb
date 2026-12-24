a = [[1], [2]]
t = Thread.new { b = a.map { |x| x }; b.each { |z| z << 1 }; 0 }
u = Thread.new { a[0].size }
p t.value, u.value
