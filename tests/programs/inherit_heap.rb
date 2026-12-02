# 段階40: 継承とヒープに置くクラス（親と子のどちらか・両方が attr_writer を持つ）と、引数を書かない super。
class Point
  attr_reader :x, :y

  def initialize(x, y)
    @x = x
    @y = y
  end

  def sum
    x + y
  end
end

class MovablePoint < Point
  attr_writer :x

  def shift(d)
    self.x = x + d
    self
  end
end

class Box
  attr_accessor :w

  def initialize(w)
    @w = w
  end

  def scale(k)
    @w = @w * k
  end
end

class LabeledBox < Box
  attr_accessor :label

  def initialize(w, label)
    super(w)
    @label = label
  end

  def scale(k)
    super
    @label = @label + "*"
  end
end

m = MovablePoint.new(1, 2)
m.shift(10)
puts m.sum
puts m.x
b = LabeledBox.new(2, "b")
b.scale(3)
b.scale(2)
puts b.w
puts b.label
b.w = 5
puts b.w
puts b.is_a?(Box)
