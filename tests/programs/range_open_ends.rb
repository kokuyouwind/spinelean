# 端が nil かもしれない Range と、オブジェクトの Range の dup・clone・入れ子の inspect（docs/decisions/2026-12-25-range-values-more.md）
class Step
  attr_reader :n

  def initialize(n) = @n = n
  def <=>(other) = n <=> other.n
  def succ = Step.new(n + 1)
  def inspect = "s#{n}"
end

def bound(n) = n < 0 ? nil : n

def part(xs, from, to) = xs[bound(from)..bound(to)]

p part([1, 2, 3, 4], 1, 2), part([1, 2, 3, 4], -1, 1), part([1, 2, 3, 4], 2, -1), part([1, 2, 3, 4], -1, -1)
p part("abcd", -1, -1), part("abcd", 1, -1)

r = Step.new(1)..Step.new(3)
p [r, [r]], r.to_a
p r.dup.frozen?, r.clone.frozen?
puts "the methods of a range"
r.each { |s| print s.n, " " }
puts
