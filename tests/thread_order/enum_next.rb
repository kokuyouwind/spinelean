e = [1, 2, 3].each
p 2.times.map { Thread.new { e.next } }.map(&:value)
