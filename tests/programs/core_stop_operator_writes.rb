# 定義し直した演算子の `x += v`。受け手と添字は1度だけ求める
class Integer
  def +(o) = [:plus, self, o]
end
class Point
  attr_accessor :x
  def initialize = @x = 1
end
def key = (puts "key"; 0)
a = 1
a += 2
xs = [1, 2]
xs[key] += 5
pt = Point.new
pt.x += 3
b = 7
p a, xs, pt.x, (b += 1), b
