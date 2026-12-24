$n = 0
class X
  include Comparable
  attr_accessor :v
  def initialize(v) = @v = v
  def <=>(o) = ($n += 1; 0)
end
x = X.new(1)
y = X.new(1)
f = 2.times.map { Thread.new { [x, y].sort; $n } }
p f.map(&:value)
