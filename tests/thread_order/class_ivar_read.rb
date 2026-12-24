class C
  @n = 0
  def self.t = @n = 5
  def self.r = @n
end
t = Thread.new { C.r }
C.t
p t.value
