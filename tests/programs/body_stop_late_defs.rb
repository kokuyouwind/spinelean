# 条件の中の、引数のない def と、それを呼ぶほかの def（docs/decisions/2026-12-30-class-body-stops.md）

class A
  def self.reg = (@reg ||= []) if ARGV.empty?
  def self.use = reg
end

class B < A
  reg << 1
end

A.reg << 2
p A.use, B.use, B.reg()
