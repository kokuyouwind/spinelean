A = [1]
t = Thread.new { A.sum }
A.push(5)
p t.value
