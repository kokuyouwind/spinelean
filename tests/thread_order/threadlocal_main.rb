t = Thread.new { Thread.current[:a] = 1; Thread.main[:a] }
Thread.current[:a] = 5
p t.value
