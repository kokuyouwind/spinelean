class C
  def v; @v = (@v || 0) + 1; @v; end
end
c = C.new
p 2.times.map { Thread.new { c.v } }.map(&:value)
