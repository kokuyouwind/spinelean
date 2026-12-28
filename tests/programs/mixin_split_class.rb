# <=>・each は上のクラス、include は下のクラスにあり、その下のクラスを後で開き直すもの（docs/decisions/2026-12-28-core-reopen-rest.md）
class Size
  attr_reader :n
  def initialize(n) = @n = n
  def <=>(o) = n <=> o.n
end
class Ranked < Size
  include Comparable
end
p Ranked.new(1) < Ranked.new(2), Ranked.new(1) == Ranked.new(1)
class Ranked
  def twice = 1
end
p Ranked.new(1) >= Ranked.new(2), Ranked.new(3).clamp(Ranked.new(1), Ranked.new(2)).n, Ranked.new(1).twice
class Coll
  def each
    yield 2
    yield 1
  end
end
class Kid < Coll
  include Enumerable
end
p Kid.new.sort, Kid.new.map { |x| x + 1 }
class Kid
  def more = to_a + [first]
end
p Kid.new.more, Kid.new.include?(2)
