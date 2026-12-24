class X
  def initialize; @n = 0; end
  def to_s; @n += 1; "x#{@n}"; end
end
x = X.new
p 2.times.map { Thread.new { "#{x}" } }.map(&:value)
