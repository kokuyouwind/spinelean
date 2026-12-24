$c = 0
class X
  include Comparable
  def <=>(o) = ($c += 1; 0)
end
a = [X.new, X.new]
p 2.times.map { Thread.new { a.min; $c } }.map(&:value)
