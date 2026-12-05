# bin/spinelean add --by-spec の確認用（harness/spinelean_add_check.rb）。トップレベルに C.new・obj.f(...)・ブロックつきの呼び出しがあるので、
# それぞれの文の仕様が呼び出しの仕様（Call<i>）から自動で出る（段階30）。
# ひな形を埋めた例は tests/spinelean_add/SpineleanObjects.hand.lean

class Point
  attr_reader :x, :y

  def initialize(x, y)
    @x = x
    @y = y
  end

  def add(o)
    Point.new(@x + o.x, @y + o.y)
  end

  def sum
    @x + @y
  end
end

def apply(v)
  yield(v)
end

a = Point.new(1, 2)
b = Point.new(3, 4)
c = a.add(b)
puts c.sum
puts apply(5) { |v| v * 3 }
