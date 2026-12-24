# 数のパターンは、相手のクラスが定義した == を呼ぶ
class P
  attr_reader :x
  def initialize(x); @x = x; end
  def ==(o) = o.is_a?(P) ? @x == o.x : @x == o
end
def t(v)
  case v
  when 1 then puts "one"
  when 2.0 then puts "two"
  else puts "other"
  end
  p 1 === v
  case v
  in 1 then puts "I"
  in _ then puts "J"
  end
end
[P.new(1), P.new(2), P.new(3)].each { |v| t(v) }
t(1)
