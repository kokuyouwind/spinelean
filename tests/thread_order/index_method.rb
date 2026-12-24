$n = 0
class X
  attr_accessor :v
  def initialize(v) = @v = v
  def [](i) = ($n += 1; 1)
end
x = X.new(1)
y = X.new(1)
f = 2.times.map { Thread.new { x[1]; $n } }
p f.map(&:value)
