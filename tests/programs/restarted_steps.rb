# クラスの値への send と、initialize の呼び直し（docs/decisions/2026-12-31-class-value-send.md）
class Step
  def initialize(n) = @n = n
  def n = @n
  def restart(n) = initialize(n)
  def self.run(x) = x + 1
end

class Twice < Step
  def self.run(x) = x * 2
end

def run_on(k, x) = k.send(:run, x)

p [Step, Twice].map { |k| run_on(k, 5) }
s = Step.new(1)
s.restart(4)
p s.n
s.send(:initialize, 9)
p s.n
p Twice < Step, Step <= Twice, Step.send(:superclass)
