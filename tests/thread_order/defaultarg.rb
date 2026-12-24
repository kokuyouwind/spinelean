def g(x = ($k = ($k || 0) + 1)) = x
p 2.times.map { Thread.new { g } }.map(&:value)
