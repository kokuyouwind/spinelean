# spinel-refuses: super を使う initialize をメソッドから呼び直す形を Spinel が断る
# initialize の呼び直し（docs/decisions/2026-12-31-class-value-send.md）。引数の数が違うと、中身は変わらない
class Point
  attr_reader :x
  def initialize(x) = @x = x
  def again(x) = initialize(x)
end
class Named < Point
  attr_reader :y
  def initialize(x, y = x + 1)
    super(x)
    @y = y
  end

  def reset = initialize(0)
end
class Quiet
  def initialize = nil
  def go = initialize
end

def try
  yield
rescue NoMethodError, ArgumentError => e
  [e.class, e.message]
end

o = Named.new(1, 2)
p o.again(5), o.x, o.y
p o.reset, o.x, o.y
p o.send(:initialize, 7, 8), o.x, o.y
p try { o.send(:initialize) }, o.x
p try { o.public_send(:initialize, 1) }, try { o.initialize(1) }, o.x
p o.__send__("initialize", 3), [o.x, o.y]
p Quiet.new.go
