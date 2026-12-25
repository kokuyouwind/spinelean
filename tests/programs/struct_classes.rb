# Struct のクラスを継承して作る形と、クラスの値から作る形（docs/decisions/2026-12-25-struct-classes.md）
class Base < Struct
  def pair(o) = [self, o]
  def describe = "#{self.class}(#{to_a.join(", ")})"
end

Point = Base.new(:x, :y) do
  def <=>(o) = x <=> o.x
  def initialize(x, y = 7)
    super
  end
end

class Named < Base.new(:name, :age)
  def name = super.to_s.upcase
  def to_s = "<#{name}>"
end

a = Point.new(1)
b = Point.new(2, 5)
p a, b, a <=> b, a.pair(b)
puts a.describe, "#{b}"
p a == Point.new(1, 7), a.eql?(Point.new(1, 7)), a == Point.new(1, 8)

n = Named.new("ann", 30)
puts n, n.describe
p n, n.name, n[0], n["age"], n[-1], n.to_h
n.age += 1
n[:age] += 1
p n.age, n.values, n.size

begin
  n[2]
rescue IndexError => e
  puts e.message
end
begin
  n[:zork]
rescue NameError => e
  puts e.message
end
begin
  Point.new(1, 2, 3)
rescue ArgumentError => e
  puts e.class
end

case b
in [x, y] then p x * y
end
case b
in { x: } then p x
end
case n
when Struct then puts "struct"
end

x, y = *b
p x, y
b.each_pair { |k, v| puts "#{k}=#{v}" }
p b.map { |v| v * 2 }, b.sum, b.select(&:odd?)
p b.is_a?(Struct), b.is_a?(Enumerable), Point.members, n.members
