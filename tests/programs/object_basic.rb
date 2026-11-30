# 段階3: 値オブジェクトの基本（self、レシーバなしのインスタンスメソッドの呼び出し、代入されていないインスタンス変数、
# nil を許すフィールド、値オブジェクトと nil の ==）
class Point
  attr_reader :x, :y

  def initialize(x, y)
    @x = x
    if y > 0
      @y = y
    end
  end

  def me
    self
  end

  def sum
    x + me.x + @x
  end

  def moved(dx)
    Point.new(x + dx, 1)
  end

  def has_y?
    y != nil
  end
end

class Empty
end

p1 = Point.new(3, 0)
puts p1.sum
puts p1.has_y?
puts p1.moved(4).x
puts p1.moved(4).has_y?
puts p1.y == nil
puts p1 == nil
puts nil != p1
puts p1 == 3
puts Empty.new == nil
puts p1.me.me.x
