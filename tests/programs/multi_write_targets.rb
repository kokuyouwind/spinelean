# 左辺に添字・属性・入れ子・大域変数・定数がある多重代入と、値を使う多重代入
class Point
  attr_accessor :x, :y

  def initialize(x, y)
    self.x, self.y = x, y
  end

  def flip
    self.x, self.y = y, x
    self
  end
end

pt = Point.new(1, 2).flip
p pt.x, pt.y
pt.x, last = [7, 8]
p pt.x, last

a = [1, 2, 3]
h = {}
a[0], h[:k], c = 10, 20
p a, h, c
a[0], a[1] = a[1], a[0]
p a

(m, n), o = [1, [2, 3]], 4
p m, n, o
(q, *r), s = [1, 2, 3], 4
p q, r, s

$g, t = 5, 6
p $g, t
WIDTH, HEIGHT = 3, 4
p WIDTH * HEIGHT

def pair = (u, v = 1, 2)
p pair

def note(v)
  puts "note #{v}"
  v
end

b = [0, 0]
b[note(0)], b[note(1)] = note(2), note(3)
p b
i = 0
i, b[i] = 1, 9
p i, b
