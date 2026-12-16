# 可変長引数 *r の定義（既定引数・ArgumentError の expected 1+）、呼び出しの *xs（クラスのメソッド・self・__send__・*nil）、
# def で書いた代入のメソッドと、代入の式 o.x = e の値が e であること（docs/decisions/2026-12-16-rest-setter.md）
class Stock
  attr_reader :price
  def initialize(p0)
    @price = p0
    @log = []
  end
  def price=(v)
    @log << v
    @price = v
    :ignored
  end
  def log
    @log
  end
  def gather(a, *rest)
    [a, rest]
  end

  def opt(a, b = 10, *rest)
    [a, b, rest]
  end
  def twice(*xs)
    gather(0, *xs)
  end
end
s = Stock.new(1)
s.price = 3
p(s.price = 4)
y = (s.price = s.price + 1)
p y
p s.log
p s.gather(1)
p s.gather(1, 2, 3)
xs = [7, 8]
p s.gather(*xs)
p s.twice(5, 6)
p s.__send__(:gather, 9, *xs)
p s.gather(1, *nil)
p s.opt(1), s.opt(1, 2), s.opt(1, 2, 3, 4)
ys = [1]
z = s.gather(*ys)
z[1] << 5
p ys, z
t = s
t.price = 30
p t.price
p(t.price = s.log.size)
begin
  s.gather
rescue ArgumentError => e
  p e.message
end
