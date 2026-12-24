$n = 0
class X
  include Comparable
  attr_accessor :v
  def initialize(v) = @v = v
  def hash = ($n += 1; 1)
end
x = X.new(1)
y = X.new(1)
f = 2.times.map { Thread.new { h = { x => 1 }; h[y]; $n } }
p f.map(&:value)
