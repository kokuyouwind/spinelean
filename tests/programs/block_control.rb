# 段階7: next / break / block_given? のいろいろな形（docs/decisions/2026-11-30-block-control.md）
class Walker
  def initialize(xs)
    @xs = xs
  end

  def each
    i = 0
    while i < @xs.size
      yield @xs[i]
      i = i + 1
    end
    -1
  end

  def outer
    inner { yield + 1 }
  end

  def inner
    r = yield
    puts "inner-after"
    r * 2
  end

  def given
    if block_given?
      [1, 2].each { |x| puts block_given? }
    end
    block_given?
  end
end

w = Walker.new([3, 8, 5, 12])
z = 0
v = w.outer { z = 5; break 42 }
puts v
puts z
puts w.each { |x| next if x == 8; puts x }
puts w.each { |x| break x * 10 if x > 4; puts x }
puts w.given { 1 }
puts w.given
i = 0
r = while i < 10
  i = i + 1
  next if i % 2 == 0
  break i * 100 if i > 6
  puts i
end
puts r
r2 = while i < 3
end
puts r2
puts 5.times { |k| break k if k == 3 }
a = [1, 2, 3, 4].map { |x| next 0 if x % 2 == 0; x }
puts a.size
puts a[1]
puts a[2]
puts [1, 2, 3].map { |x| break -1 if x == 2; x }
puts block_given?
q = [10, 20, 30].each do |x|
  y = 0
  while true
    y = y + 1
    break if y == 2
  end
  break x + y if x == 20
end
puts q
