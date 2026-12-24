class C
  @@n = 0
  def self.t = @@n += 1
end
p 2.times.map { Thread.new { C.t } }.map(&:value)
