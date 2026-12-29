# Integer() が呼ぶ to_int の中から、Proc の return で外のメソッドを終わらせる形。CRuby は飛び越しを捨てて to_i へ進む
class Asks
  def initialize(pr) = @pr = pr
  def to_int = @pr.call
  def to_i = 7
end

class Named
  define_method(:to_str) { "n" }
end

def plain = Integer(Asks.new(proc { 5 }))

def quiet = Integer(Asks.new(lambda { return "no" }))

p plain, quiet, [1, 2, 3].first(Asks.new(proc { 2 }))
