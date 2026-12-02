# 段階38: 多重代入（入れ替え・配列の分解・左辺と右辺の数の違い・while / until / if / each の中・インスタンス変数）
a, b = 1, 2
p [a, b]
a, b = b, a
p [a, b]
c, d = [3, 4]
p [c, d]
e, f, g = 5, 6
p [e, f, g]
h, i = 7
p [h, i]
j, k = 1, 2, 3
p [j, k]
xs = [8, 9, 10]
l, m = xs
p [l, m]
n, o = nil
p [n, o]
s, t = "str"
p [s, t]
u, v = :sym, {a: 1}
p [u, v]
w = 1
w, z = z, w
p [w, z]

def fib(n)
  x, y = 0, 1
  i = 0
  while i < n
    x, y = y, x + y
    i += 1
  end
  x
end

p fib(10)

def gcd(a, b)
  until b == 0
    a, b = b, a % b
  end
  a
end

p gcd(48, 18)

def sorted2(a, b)
  a, b = b, a if a > b
  [a, b]
end

p sorted2(5, 3)
p sorted2(1, 4)

def minmax(xs)
  lo, hi = xs[0], xs[0]
  xs.each do |x|
    lo, hi = (x < lo ? x : lo), (x > hi ? x : hi)
  end
  [lo, hi]
end

p minmax([3, 1, 4, 1, 5, 9, 2, 6])
q, r = minmax([7, -2, 5])
puts q, r

class Point
  attr_reader :x, :y

  def initialize(x, y)
    @x, @y = x, y
  end

  def swap!
    @x, @y = @y, @x
    self
  end

  def to_a
    [@x, @y]
  end
end

pt = Point.new(1, 2)
p pt.to_a
p pt.swap!.to_a

def counter
  total, count = 0, 0
  add = proc do |x|
    total, count = total + x, count + 1
    nil
  end
  add.call(3)
  add.call(4)
  [total, count]
end

p counter
