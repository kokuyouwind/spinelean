# 受け取った引数をどこにも渡さない `...`（docs/decisions/2027-01-01-argument-rest-stops.md）
class Null
  def each(...) = block_given? ? yield(1) : :none
end
class Filter
  def call(subject, *arguments, **options, &block) = [subject, arguments, options, block.nil?]
end
p Null.new.each, Null.new.each { |x| x + 1 }, Filter.new.call(1, 2, a: 1) { }
class Holder
  def f(...) = 1
  def g(a, ...) = a
  def h(...)
    [block_given?, yield]
  end
end
n = Holder.new
p n.f, n.f(1, *[2], k: 1) { }, n.g(1), n.g(1, 2, a: 3), n.g({a: 1}), (n.g(a: 1) rescue $!.message), n.h(1) { 3 }
p((n.g rescue $!.message), (n.h(1, a: 2) rescue $!.message))
def top(...) = 5
p top(1, 2, a: 3) { 4 }, top
def self.q(...) = 7
p q(1)
