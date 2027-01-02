# spinel-bug: reports/2027-01-02-range-step-compare-count.md
# 自作の値の Range#step が <=> を呼ぶ順。CRuby は繰り返しの最初にも始まりと終わりを比べる
class V
  include Comparable
  attr_reader :n
  def initialize(n) = @n = n
  def <=>(o) = (puts "#{n}<=>#{o.n}"; n <=> o.n)
  def +(k) = V.new(n + k)
  def inspect = "V#{n}"
end
r = V.new(1)..V.new(4)
r.step(2) { |x| p x }
puts "to_a"
p r.step(3).to_a
puts "same"
p (V.new(1)..V.new(1)).step(2).to_a
puts "backwards"
p (V.new(3)..V.new(1)).step(2).to_a
