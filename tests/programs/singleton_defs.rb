# クラスの外に書いた `def C.f`・`def o.f` と、ブロックを渡す new
class Calc
  def initialize(base)
    @base = base
    yield self if block_given?
  end

  def add(x) = @base + x
  def base = @base
end

def Calc.zero = new(0)

calc = Calc.new(10) { |c| puts "made #{c.base}" }
p calc.add(1), Calc.new(1).base

greeter = Object.new
def greeter.hello(name) = "hello #{name}"
puts greeter.hello("lean")
