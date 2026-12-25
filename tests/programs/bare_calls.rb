# 上のクラスにないメソッドの受け手なしの呼び出し、どこにもない名前、self.f、トップレベルの @x
# （docs/decisions/2026-12-25-bare-calls.md・2026-12-25-method-places.md）
class Shape
  def initialize(n) = @n = n
  def show = "#{name_of}: #{area}"
  def twice = [1, 2].map { |k| k * area }
  def self.unit = new(1).area + extra
  def self.extra_or_none
    extra
  rescue NameError => e
    e.message
  end
end

class Square < Shape
  def area = @n * @n
  def self.extra = 100

  private

  def name_of = "square"
end

class Line < Shape
  def name_of = "line"
end

s = Square.new(3)
p s.show, s.twice, Square.unit, Square.extra_or_none, Shape.extra_or_none

begin
  Line.new(2).show
rescue NoMethodError
  puts "not here"
rescue NameError => e
  puts e.class, e.message
end

def missing = zork

begin
  missing
rescue NameError => e
  puts e.class, e.message
end

@log = []
def note(x) = (@log << x; @log.size)
def note_twice(x) = [self.note(x), self.note(x + 1)]

class Reader
  def initialize = @log = "own"
  def log = @log
end

p note_twice(5), @log, Reader.new.log
[7, 8].each { |x| @last = x }
p @last, @none
@count ||= 3
add = ->(n) { @count += n }
add.call(4)
puts "count #{@count}"
