# 段階42: Data・module の include・Struct の to_h・members・each
module Describe
  def describe
    "#{label}: #{size_text}"
  end

  def size_text
    "size " + area.to_s
  end
end

module Labeled
  def label
    "shape"
  end
end

Rect = Data.define(:w, :h) do
  include Labeled
  include Describe
  def area
    w * h
  end
end

class Square
  include Describe
  include Labeled
  def initialize(s)
    @s = s
  end

  def area
    @s * @s
  end

  def label
    "square"
  end
end

class Base
  def label
    "base"
  end
end

class Child < Base
  include Labeled
end

r = Rect.new(2, 3)
puts r.area
puts r.describe
p r
puts r
puts "#{r}"
p r.to_h
p r.members
k = Rect.new(w: 4, h: 5)
p k
p r == Rect.new(2, 3)
p r == k
p r != k
r2 = r.with(h: 10)
p r2
p r
p r.with(w: 7, h: 1)
puts Square.new(3).describe
puts Child.new.label
p Square.new(2).is_a?(Describe)
p Square.new(2).is_a?(Labeled)
p r.is_a?(Data)
p r.is_a?(Struct)
p r.is_a?(Describe)
p Child.new.is_a?(Labeled)
p Child.new.is_a?(Base)
p Base.new.is_a?(Labeled)

Pair = Struct.new(:a, :b)
s = Pair.new(1, "x")
p s.to_h
p s.members
s.each { |v| p v }
t = 0
Pair.new(3, 4).each { |v| t += v }
puts t
p s.each { |v| v }

begin
  Rect.new(1)
rescue ArgumentError => e
  puts e.message
end
begin
  Rect.new
rescue ArgumentError => e
  puts e.message
end
begin
  Rect.new(1, 2, 3)
rescue ArgumentError => e
  puts e.message
end
