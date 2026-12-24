a = []
p 2.times.map { |i| Thread.new { a.send(:push, i).size } }.map(&:value)
