# to_a を定義したオブジェクトを `*` で配列に開く形
class Leg
  attr_reader :from, :to

  def initialize(from, to)
    @from = from
    @to = to
  end

  def to_a = [@from, @to]
end

class LostLeg < StandardError
end

class ClosedLeg < LostLeg
end

def stops(leg, last) = [0, *leg, last]

def distance(leg)
  from, to = *leg
  raise ClosedLeg, "closed" if to < from

  to - from
end

p stops(Leg.new(3, 8), 24)
p distance(Leg.new(3, 8))
begin
  distance(Leg.new(8, 3))
rescue LostLeg => e
  p e.class, e.message
end
