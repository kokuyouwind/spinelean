# `==` が、比べている配列・Hash・Struct を書き換えてから例外を投げる。比べるのはそこで終わり、書き換えた中身が残る
class Bomb
  def initialize(&f)
    @f = f
  end

  def ==(other)
    @f.call
    raise ArgumentError, "stop"
  end
end

Slot = Struct.new(:x, :y)

xs = [1, Bomb.new { xs << 9 }, 3]
begin
  p xs == [1, 2, 3]
rescue ArgumentError => e
  p e.message, xs.size, xs.last
end

ys = [1, 2, 3]
begin
  p [1, Bomb.new { ys.clear }, 3] == ys
rescue ArgumentError
  p ys
end

h = { a: 1, b: 0 }
h[:b] = Bomb.new { h.delete(:a) }
begin
  p h == { a: 1, b: 2 }
rescue ArgumentError
  p h.keys
end

s = Slot.new(1, 2)
s.x = Bomb.new { s.y = 7 }
begin
  p s == Slot.new(1, 2)
rescue ArgumentError
  p s.y
end

zs = [0]
zs << Bomb.new { zs.push(5) }
begin
  p zs.include?(5)
rescue ArgumentError
  p zs.size, zs[2]
end
begin
  p zs.index(5)
rescue ArgumentError
  p zs.size
end
