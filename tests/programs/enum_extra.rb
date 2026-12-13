# include Enumerable したクラスの compact・drop・each_entry・one?（docs/decisions/2026-12-13-struct-enumerable.md）
class Bag
  include Enumerable

  def initialize(xs)
    @xs = xs
  end

  def each
    @xs.each { |x| yield x }
    self
  end
end

g = Bag.new([nil, 2, 3, nil])
p g.compact
p g.drop(2)
p g.one?
p g.one? { |v| v == 3 }
p g.one?(nil)
g.each_entry { |v| p v }
