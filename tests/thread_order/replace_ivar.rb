class C
  def initialize; @a = [1]; end
  def start = Thread.new { @a.size }
  def grow = @a << 2
end
c = C.new
t = c.start
c.grow
p t.value
