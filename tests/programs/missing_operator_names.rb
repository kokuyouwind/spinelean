# spinel-bug: reports/2026-12-28-missing-operators.md
# 演算子と、inject に渡した名前も method_missing に届く
class Trace
  def method_missing(name, *args) = [name, args]
end
o = Trace.new
p [o, 5].inject(:+)
p [[o, 1]].map { |a, b| a - b }
p o =~ 1
