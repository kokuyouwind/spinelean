class X
  include Enumerable
  def initialize = @n = 0
  def each; @n += 1; yield @n; end
end
x = X.new
p 2.times.map { Thread.new { x.map { |v| v } } }.map(&:value)
