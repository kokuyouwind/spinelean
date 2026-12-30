# Fiber に足したメソッドと、include したモジュール
class Fiber
  def twice = [resume, resume]
end
module Lab
  def lab = alive? ? "live" : "dead"
end
Fiber.include(Lab)
f = Fiber.new { Fiber.yield 1; Fiber.yield 2; 3 }
p f.twice, f.lab, f.resume, f.alive?
