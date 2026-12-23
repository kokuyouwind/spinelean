# 名前で呼ぶ public_send と method
class Calc
  def initialize(base)
    @base = base
  end

  def add(x) = @base + x
  def scale(x, y) = @base * x + y
end

calc = Calc.new(10)
%w[add].each { |m| p calc.public_send(m, 1) }
p calc.public_send(:scale, 2, 3)
p calc.method(:add).call(5)
scale = calc.method(:scale)
p scale.call(3, 4), scale.(1, 1)
