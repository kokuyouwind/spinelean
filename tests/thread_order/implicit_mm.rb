$n = 0
class X
  include Comparable
  attr_accessor :v
  def initialize(v) = @v = v
  def method_missing(m, *a) = ($n += 1; 0)
  def respond_to_missing?(*) = true
end
x = X.new(1)
y = X.new(1)
f = 2.times.map { Thread.new { x.foo; $n } }
p f.map(&:value)
