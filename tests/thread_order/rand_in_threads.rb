srand(1)
p 2.times.map { Thread.new { rand(100) } }.map(&:value).sort
