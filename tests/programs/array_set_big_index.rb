# 配列の外の添字への代入: 間は nil で埋める。long に収まらない添字は RangeError で、配列は変わらない
def put(xs, i)
  xs[i] = 7
  xs.size
rescue IndexError, RangeError => e
  "#{e.class}: #{e.message}"
end

xs = [1, 2]
puts put(xs, 5)
p xs
puts put(xs, 2**64)
puts put(xs, -(2**64))
puts put(xs, -(2**62))
puts put(xs, -6)
puts put(xs, 100_000)
puts xs.size
puts xs.compact.size
