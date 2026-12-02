# is_a?・kind_of?（段階39。docs/decisions/2026-12-02-raise-rescue-defaults.md）
class Point
  attr_reader :x
  def initialize(x)
    @x = x
  end
end

puts 1.is_a?(Integer)
puts 1.is_a?(Numeric)
puts 1.is_a?(Comparable)
puts 1.is_a?(Float)
puts 1.5.kind_of?(Numeric)
puts "s".is_a?(String)
puts "s".is_a?(Comparable)
puts :s.is_a?(Symbol)
puts nil.is_a?(NilClass)
puts nil.is_a?(Object)
puts true.is_a?(TrueClass)
puts [1].is_a?(Enumerable)
puts({ 1 => 2 }.is_a?(Hash))
puts (1..2).is_a?(Range)
puts Point.new(1).is_a?(Point)
puts Point.new(1).is_a?(Object)
puts Point.new(1).is_a?(Integer)

def gcd(a, b)
  raise TypeError, "not an integer" unless a.is_a?(Integer) && b.is_a?(Integer)
  while b != 0
    a, b = b, a % b
  end
  a
end

puts gcd(12, 18)
begin
  gcd(1.5, 2)
rescue TypeError => e
  puts e.message
end

begin
  raise ArgumentError, "x"
rescue => e
  puts e.is_a?(ArgumentError)
  puts e.is_a?(StandardError)
  puts e.is_a?(Exception)
  puts e.is_a?(TypeError)
end
