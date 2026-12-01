def uniq(xs)
  h = {}
  xs.each { |x| h[x] = true }
  h.keys
end
def index_of(xs, v)
  found = nil
  xs.each_with_index { |x, j| found = j if found == nil && x == v }
  found
end
def reverse_arr(xs)
  ys = []
  i = xs.length - 1
  while i >= 0
    ys.push(xs[i])
    i -= 1
  end
  ys
end
xs = [3, 1, 4, 1, 5, 9, 2, 6]
xs.push(5)
xs.push(3)
puts xs.length
puts xs[0]
puts xs[-1]
puts xs.count(9) > 0
puts uniq(xs).length
puts xs.max
puts reverse_arr(xs.sort).inspect
ys = xs.select { |x| x % 2 == 0 }
p ys
puts xs.pop
puts index_of(xs, 4)
