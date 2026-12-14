# Enumerable のブロックつきの sort（include Enumerable したクラスと Struct。docs/decisions/2026-12-14-builtin-enum-rest.md）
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

b = Bag.new([3, 1, 2])
p b.sort { |x, y| y <=> x }
p b.sort
T = Struct.new(:a, :b, :c)
p T.new(5, 9, 7).sort { |x, y| y <=> x }
