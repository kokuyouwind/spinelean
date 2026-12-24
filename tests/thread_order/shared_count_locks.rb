# 別の Mutex で同じ場所に足す
m = Mutex.new
n = Mutex.new
h = {a: 0}
ts = [Thread.new { m.synchronize { h[:a] += 1 } }, Thread.new { n.synchronize { h[:a] += 1 } }]
ts.each(&:join); p h
