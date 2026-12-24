n = 0
f = -> { n += 1 }
p 2.times.map { Thread.new { f.call } }.map(&:value)
