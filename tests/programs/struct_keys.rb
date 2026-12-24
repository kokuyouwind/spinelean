# Struct と Data のオブジェクトは、メンバーの中身で比べるキーになる
require "set"

Point = Struct.new(:x, :y)
Color = Data.define(:name, :level)

def structs
  h = { Point.new(1, 2) => "a" }
  h[Point.new(3, 4)] = "b"
  h[Point.new(1, 2)] = "c"
  p h
  p h[Point.new(3, 4)], h.key?(Point.new(2, 1)), h.delete(Point.new(1, 2)), h.size
  p [Point.new(1, 2), Point.new(2, 1), Point.new(1, 2)].uniq
  p [Point.new(1, 2), Point.new(1, 2)].tally
end

def datas
  h = Hash.new(0)
  [Color.new("red", 1), Color.new("blue", 1), Color.new("red", 1)].each { |c| h[c] += 1 }
  p h, h[Color.new("red", 1)], h[Color.new("red", 2)]
  s = Set.new([Color.new("red", 1), Color.new("red", 1)])
  p s.size, s.include?(Color.new("red", 1)), s.include?(Color.new("blue", 1))
end

structs
datas
