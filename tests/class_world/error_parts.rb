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

# もう一度 initialize すると、渡さなかった receiver と key は残り、文面は変わる
again = KeyError.new("old", receiver: 5, key: 6)
again.send(:initialize, "new")
report { raise again }

# 別名を protected にしたメソッドは、元の定義のクラスのものとして調べる
class Base
  def run(other) = other.hidden_area(2)
end

class Shape
  alias hidden_area area
  protected :hidden_area
end
report { Base.new.run(shape) }

# トップレベルの include は、プログラムが定義した Object.include を通らない
module Farewell
  def bye = "bye"
end

def Object.include(*) = puts("not called")
include Farewell
report { 3.bye }
