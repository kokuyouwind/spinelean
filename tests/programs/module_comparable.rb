# 段階43: モジュールの関数（def self.f・M.f・M::K）と include Comparable（docs/decisions/2026-12-02-module-comparable.md）
module MathU
  LIMIT = 10
  BASE = LIMIT * 2
  def self.square(x)
    x * x
  end
  def self.cube(x)
    square(x) * self.square(1) * x
  end
  def self.limit
    LIMIT + BASE
  end
end

def helper(x)
  x + 1
end

module Tools
  def self.twice(x)
    helper(x) * 2
  end
end

puts MathU.square(3)
puts MathU.cube(2)
puts MathU::LIMIT
puts MathU::BASE
puts MathU.limit
puts Tools.twice(4)

class Ver
  include Comparable
  attr_reader :major, :minor
  def initialize(major, minor)
    @major = major
    @minor = minor
  end
  def <=>(other)
    return nil unless other.is_a?(Ver)
    if @major == other.major
      @minor <=> other.minor
    else
      @major <=> other.major
    end
  end
end
a = Ver.new(1, 2)
b = Ver.new(1, 5)
c = Ver.new(2, 0)
puts a < b
puts b > c
puts a <= a
puts a >= b
puts a == Ver.new(1, 2)
puts a != b
puts a == 5
puts 5 == a
puts b.between?(a, c)
puts c.between?(a, b)
puts c.clamp(a, b).minor
puts a.clamp(b, c).minor
puts b.clamp(a, c).minor
puts a.clamp(nil, b).minor
puts c.clamp(a, nil).minor
puts a.is_a?(Comparable)
puts 3.is_a?(Comparable)
puts (1 <=> 2)
puts (2 <=> 2)
puts (3.5 <=> 2)
p (1 <=> "a")
puts ("abc" <=> "abd")
puts ("b" <=> "a")
p (:a <=> :b)
p (nil <=> nil)
begin
  a < 5
rescue ArgumentError => e
  puts e.message
end
begin
  a.clamp(c, b)
rescue ArgumentError => e
  puts e.message
end
begin
  a.between?(b, "x")
rescue ArgumentError => e
  puts e.message
end
begin
  a > nil
rescue ArgumentError => e
  puts e.message
end
begin
  a < :sym
rescue ArgumentError => e
  puts e.message
end
begin
  a <= 2.5
rescue ArgumentError => e
  puts e.message
end
puts a.between?(c, "x")
