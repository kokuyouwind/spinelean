$n = 0
class X
  include Comparable
  attr_accessor :v
  def initialize(v) = @v = v
  def inspect = ($n += 1; "X")
end
x = X.new(1)
y = X.new(1)
f = 2.times.map { Thread.new { [x].inspect; $n } }
p f.map(&:value)
