# 座標のオブジェクトをキーにした覚え書き。同じ座標なら、別に作ったオブジェクトで引ける
class Point
  attr_reader :x, :y

  def initialize(x, y)
    @x = x
    @y = y
  end

  def eql?(other) = @x == other.x && @y == other.y
  def hash = [@x, @y].hash
end

def remember(memo, x, y, v)
  memo.store(Point.new(x, y), v)
  memo[Point.new(x, y)]
end

memo = {}
puts remember(memo, 1, 2, "a")
puts remember(memo, 2, 1, "b")
puts remember(memo, 1, 2, "c")
puts memo.size
