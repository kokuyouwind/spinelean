x = 1
t = Thread.new { x }
[5].each { |v| x = v }
p t.value
