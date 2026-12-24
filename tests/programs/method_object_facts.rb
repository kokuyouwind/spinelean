# Method と UnboundMethod: arity・owner・parameters・super_method・unbind・bind と、組み込みのメソッドの Method
class Shape
  def initialize(w)
    @w = w
  end

  def area(k, extra = 2) = @w * k + extra
  def scale(k) = @w * k
end

class Square < Shape
  def area(k, extra = 5) = @w * @w * k + extra
end

class Tool
  def self.twice(x) = x * 2
end

def shout(s) = s.upcase + "!"

sq = Square.new(3)
m = sq.method(:area)
p m.arity, m.name, m.owner, m.parameters
p m.call(1), m.call(1, 0), m.(2)
p m.super_method.call(1), m.super_method.super_method
p sq.method(:scale).owner

u = m.unbind
p u.bind(Square.new(10)).call(1)
p Shape.instance_method(:area).bind(sq).call(1)
p Shape.instance_method(:area).bind_call(sq, 1, 0)
begin
  u.bind(Shape.new(1))
rescue TypeError => e
  puts e.message
end
begin
  m.call
rescue ArgumentError => e
  puts e.message
end

p [1, 2].map(&sq.method(:scale)), [1, 2].map(&Tool.method(:twice)), %w[1 2].map(&method(:Integer))
table = { shout: method(:shout), twice: Tool.method(:twice), index: "hello".method(:index) }
p table[:shout].call("hi"), table[:twice].call(4), table[:index].call("l")
rotate = [3, 1, 2].method(:rotate)
p rotate.call, rotate.call(2)
%w[a b].each(&method(:puts))
