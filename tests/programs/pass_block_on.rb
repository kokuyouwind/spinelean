# 受け取ったブロックを、クラスの関数と、Enumerable を include したクラスのメソッドに & で渡す（docs/decisions/2026-12-25-misfit-calls.md）
class Meter
  def self.run(x) = yield(x)
  def self.twice(x, &b) = run(run(x, &b), &b)
end

class Marks
  include Enumerable
  def initialize(xs) = @xs = xs
  def each = @xs.each { |x| yield x }
end

class Sheet
  def count = :sheet
  def find_all = [:sheet]
end

p Meter.twice(5) { |x| x * 3 }

def count_if(v, &b) = v.count(&b)
def pick(v, &b) = v.find_all(&b)

[Marks.new([3, 8, 5]), [4, 9], Sheet.new].each { |v| p count_if(v) { |x| x > 4 }, pick(v) { |x| x.odd? } }
p Marks.new([1, 2, 3, 4]).find_all(&:even?)
