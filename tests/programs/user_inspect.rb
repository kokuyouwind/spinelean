# ユーザーのクラスのオブジェクトの inspect と to_s（docs/decisions/2026-12-19-user-inspect.md）。
# p は既定の Object#inspect（#<C:0x… @a=1>）か、クラスの inspect で書き、puts・print は既定の Object#to_s（#<C:0x…>）を書く。
# アドレスは実行ごとに変わるので、差分テストは 0x と16桁を決まった文字列に置き換えてから比べる（harness/runners.rb）
class Pair
  def initialize(a, b)
    @a = a
    @b = b
    @a = a + 1
  end
end

class Empty
end

class Counter
  attr_reader :n

  def initialize(name)
    @name = name
    @n = 0
  end

  def bump
    @n += 1
    @name = "c#{@n}"
    @log = [@n]
    self
  end
end

class Point
  def initialize(x, y)
    @x = x
    @y = y
  end

  def inspect
    "(#{@x}, #{@y})"
  end
end

class Box
  def initialize(item)
    @item = item
    @items = [item, nil]
    @h = { k: item }
  end
end

class Noisy
  def initialize
    @seen = 0
  end

  def inspect
    @seen += 1
    puts "inspecting"
    "Noisy#{@seen}"
  end
end

class Bytes
  def inspect
    "bytes".b
  end
end

Vec = Struct.new(:x, :y)

p Pair.new(1, "s")
p Empty.new
c = Counter.new("c")
p c
c.bump
c.bump
p c
p Point.new(1, 2)
p [Point.new(3, 4), Empty.new, nil]
p Box.new(Point.new(5, 6))
p Box.new(Pair.new(7, :sym))
p Vec.new(Point.new(0, 0), 1)
h = {}
h[c] = Point.new(8, 9)
p h
n = Noisy.new
p n, n
x = p Point.new(1, 1)
puts x.inspect
puts Empty.new
print Pair.new(0, 0), "\n"
puts [Empty.new, 1]
puts Point.new(2, 3).inspect.length
p [Bytes.new, 1]
