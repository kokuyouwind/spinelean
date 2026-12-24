class C
  def v = @v ||= [0]
  def go = v.push(1).size
end
c = C.new
p 2.times.map { Thread.new { c.go } }.map(&:value)
