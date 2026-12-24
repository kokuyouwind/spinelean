$n = 0
class X
  include Comparable
  attr_accessor :v
  def initialize(v) = @v = v
  def coerce(o) = ($n += 1; [o, 2])
end
x = X.new(1)
y = X.new(1)
f = 2.times.map { Thread.new { 1 + x; $n } }
p f.map(&:value)
