$n = 0
class X
  include Comparable
  attr_accessor :v
  def initialize(v) = @v = v
  include Enumerable
  def each = ($n += 1; yield 1)
end
x = X.new(1)
y = X.new(1)
f = 2.times.map { Thread.new { x.first; $n } }
p f.map(&:value)
