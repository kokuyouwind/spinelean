# undef・undef_method・remove_method（docs/decisions/2026-12-24-method-table.md）。undef した名前は上のクラスのものも呼べず、
# remove_method は自分の定義だけを消すので、上のクラスの定義に戻る。

class Shape
  def name = "shape"
  def sides = 0
  def area = 0
  def corner = 0
end

class Line < Shape
  undef area, corner
  def name = "line"
  def sides = 1
  remove_method :sides
end

class Segment < Line
  def corner = "again"
end

line = Line.new
puts line.name
p line.sides
begin
  line.area
rescue NoMethodError => e
  puts e.message
end
p line.respond_to?(:area), Shape.new.respond_to?(:area)
puts Segment.new.corner

class Counter
  attr_accessor :count
  undef_method :count=
  def initialize = @count = 3
  def bump = @count += 1
end

c = Counter.new
c.bump
p c.count, c.respond_to?(:count=)

def twice(x) = x * 2
p twice(4)
undef twice
begin
  twice(5)
rescue NoMethodError => e
  puts e.class
end
