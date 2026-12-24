h = Hash.new { |hh, k| hh[k] = hh.size }
p 2.times.map { |i| Thread.new { h[i] } }.map(&:value)
