h = { a: 1 }
t = Thread.new { h.each { |k, v| v }; 1 }
h[:b] = 2
p t.value
