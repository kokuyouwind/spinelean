xs = [3, 1, 4, 1, 5, 9, 2, 6]
xs.push(5)
xs << 3
puts xs.length
puts xs.first
puts xs.last
puts xs.include?(9)
puts xs.uniq.length
puts xs.max
puts xs.sort.reverse.inspect
ys = xs.select(&:even?)
p ys
puts xs.pop
puts xs.index(4)
