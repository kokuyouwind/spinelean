# 定数や、size・name という名前のメソッドが、自作の to_s を持つ例外を返す
# （docs/decisions/2026-12-27-core-inheritance-review.md）
class Failure < StandardError
  attr_accessor :step

  def to_s = "failure at #{step || "start"}"
  def code = 7
end

LAST = Failure.new("unused")
FIRST = Failure.new("a")
p LAST.code
LAST.step = "end"
puts LAST.inspect, LAST.to_s
puts FIRST.to_s, FIRST.code

def count(e) = e
puts count(Failure.new("c"))

class Report
  attr_accessor :name
end

r = Report.new
r.name = LAST
puts r.name, r.name.inspect
puts "abc".sub("b") { |x| x.upcase }
