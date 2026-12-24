$n = 0
class X
  include Comparable
  attr_accessor :v
  def initialize(v) = @v = v
  def to_proc = ($n += 1; proc { |z| z })
end
x = X.new(1)
y = X.new(1)
f = 2.times.map { Thread.new { [1].map(&x); $n } }
p f.map(&:value)
