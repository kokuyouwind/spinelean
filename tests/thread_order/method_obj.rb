$n = 0
def inc = $n += 1
m = method(:inc)
p 2.times.map { Thread.new { m.call } }.map(&:value)
