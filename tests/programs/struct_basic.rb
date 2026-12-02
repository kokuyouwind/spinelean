# 段階41: Struct（docs/decisions/2026-12-02-struct-retry.md）
Point = Struct.new(:x, :y) do
  def dist2
    x * x + y * y
  end

  def shift(d)
    self.x = x + d
    self
  end
end

class Pair < Struct.new(:left, :right)
  def sum
    left + right
  end
end

a = Point.new(3, 4)
puts a.x
puts a.y
puts a.dist2
b = a
b.x = 10
puts a.x
p a
puts a
puts "pt: #{a}"
puts a.inspect
puts a.to_s
p a.to_a
p Point.new(1)
puts Point.new(1, 2) == Point.new(1, 2)
puts Point.new(1, 2) == Point.new(1, 3)
puts Point.new(1, 2) != Point.new(2, 2)
puts Point.new(1, 2) == Pair.new(1, 2)
puts Point.new(1, 2) == 5
puts Point.new(Point.new(1, 2), "s") == Point.new(Point.new(1, 2), "s")
puts [Point.new(1, 2), Point.new(3, 4)].include?(Point.new(3, 4))
puts [Point.new(1, 2), Point.new(3, 4)].count(Point.new(1, 2))
q = Pair.new(5, 6)
puts q.sum
p q
puts a.is_a?(Point)
puts a.is_a?(Struct)
puts a.is_a?(Enumerable)
puts 1.is_a?(Struct)
p [a, q]
p a.shift(1).x
begin
  Point.new(1, 2, 3)
rescue ArgumentError => e
  puts e.message
end
