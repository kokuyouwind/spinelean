# ==・eql?・hash を定義したクラスのオブジェクトを、Hash のキーと Set の要素にする
require "set"

class Point
  attr_reader :x, :y

  def initialize(x, y)
    @x = x
    @y = y
  end

  def ==(other) = other.is_a?(Point) && @x == other.x && @y == other.y
  alias eql? ==
  def hash = [@x, @y].hash
end

# hash の値から計算する
class Money
  attr_reader :amount, :unit

  def initialize(amount, unit)
    @amount = amount
    @unit = unit
  end

  def eql?(other) = other.is_a?(Money) && @amount.eql?(other.amount) && @unit == other.unit

  def hash
    h = 17
    h = h * 31 + @amount.hash
    h ^ @unit.hash
  end
end

# hash がいつも同じ。eql? で見分ける
class Tag
  attr_reader :name

  def initialize(name) = @name = name
  def eql?(other) = other.is_a?(Tag) && @name == other.name
  def hash = 7
end

def points
  h = { Point.new(1, 2) => "a", Point.new(1, 2) => "b" }
  h[Point.new(3, 4)] = "c"
  puts h[Point.new(1, 2)], h[Point.new(3, 4)], h.size
  p h.key?(Point.new(9, 9)), h.fetch(Point.new(3, 4)), h.fetch(Point.new(4, 3), 0)
  p h.delete(Point.new(1, 2)), h.delete(Point.new(1, 2)), h.size
  p Point.new(1, 2).hash == Point.new(1, 2).hash, Point.new(1, 2).eql?(Point.new(2, 1))
end

def money
  prices = Hash.new(0)
  [Money.new(100, "yen"), Money.new(100, "usd"), Money.new(100, "yen")].each { |m| prices[m] += 1 }
  p prices.values, prices[Money.new(100, "yen")], prices[Money.new(1, "yen")]
end

def tags
  list = [Tag.new("a"), Tag.new("b"), Tag.new("a")]
  p list.uniq.size, list.tally.values, list.group_by { |t| t }.size
  s = Set.new(list)
  s << Tag.new("b") << Tag.new("c")
  p s.size, s.include?(Tag.new("c")), s.include?(Tag.new("d"))
  puts s.map { |t| t.name }.join(",")
end

# 同じオブジェクトは eql? を呼ばずに見つかる
def same_object
  a = Point.new(5, 6)
  h = { a => 1 }
  h[a] += 1
  p h[a], h[Point.new(5, 6)]
end

points
money
tags
same_object
