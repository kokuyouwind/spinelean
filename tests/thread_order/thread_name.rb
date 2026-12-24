t = Thread.new { Thread.current.name }
t.name = "x"
p t.value
