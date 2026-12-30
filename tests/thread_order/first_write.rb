class C
  def s = @s ||= [1]
end
c = C.new
2.times.map { Thread.new { c.s } }.each(&:join)
p c.s
