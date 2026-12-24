class C
  def initialize; @n = 0; @m = Mutex.new; end
  def add = @m.synchronize { @n += 1 }
  def n = @n
end
c = C.new
ts = 2.times.map { Thread.new { c.add; c.n } }
p ts.map(&:value)
