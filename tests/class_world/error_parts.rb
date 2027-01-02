# 例外の name・receiver・args・key、トップレベルの include、Method の bind_call・super_method（クラスの表を使う読み方）
module Greeting
  LIMIT = 3
  def greet(name = "you") = "hi #{name}"
end

include Greeting

class Base
  def area(x) = x
  private def secret = 1
end

class Shape < Base
  def area(x) = super + 1
  alias size_of area
end

def report
  p yield
rescue NoMethodError => e
  p [e.class, e.name, e.args, e.receiver.class]
rescue NameError => e
  p [e.class, e.name, e.receiver.class]
rescue KeyError => e
  p [e.class, e.key, e.receiver]
end

shape = Shape.new
report { greet }
report { shape.greet("Ruby") }
report { Shape::LIMIT }
report { shape.missing(1, a: 2) }
report { shape.secret }
report { nil.missing }
report { Shape::MISSING }
report { { a: 1 }.fetch(:b) }
report { raise NameError.new("made", :made, receiver: 3) }
report { raise NoMethodError.new("made", :made, [1, 2], receiver: shape) }
report { shape.method(:area).super_method.call(5) }
report { shape.method(:area).super_method.owner }
report { shape.method(:size_of).original_name }
report { Base.instance_method(:area).bind_call(shape, 7) }
report { [1, 2].map(&3.method(:+)) }
