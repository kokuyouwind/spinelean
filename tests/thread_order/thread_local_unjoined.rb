t = Thread.new { Thread.current[:a] = 1 }
p t[:a]
t.join
